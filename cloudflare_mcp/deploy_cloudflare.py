#!/usr/bin/env python3
"""Zero-dependency Cloudflare API v4 deployer for Torus Physics.

Deploys `src/worker.mjs` as a Workers ES module (`torus-physics-mcp`),
configures `torusphysics.com` DNS (GitHub Pages A/AAAA/CNAME, proxied),
sets `SSL/TLS = full`, mounts `/mcp`, `/openapi.json`, and `/api/*`
routes, and enables cookie-free Web Analytics.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import time
import urllib.error
import urllib.request
from typing import Any

CF_API_BASE = "https://api.cloudflare.com/client/v4"
SCRIPT_NAME = "torus-physics-mcp"
ZONE_DOMAIN = "torusphysics.com"
GH_PAGES_A = (
    "185.199.108.153",
    "185.199.109.153",
    "185.199.110.153",
    "185.199.111.153",
)
GH_PAGES_AAAA = (
    "2606:50c0:8000::153",
    "2606:50c0:8001::153",
    "2606:50c0:8002::153",
    "2606:50c0:8003::153",
)
GH_WWW_CNAME = "fiedorowiczsz-eng.github.io"
WORKER_ROUTES = (
    f"{ZONE_DOMAIN}/*",
    f"www.{ZONE_DOMAIN}/*",
    f"{ZONE_DOMAIN}/mcp",
    f"{ZONE_DOMAIN}/mcp/*",
    f"{ZONE_DOMAIN}/openapi.json",
    f"{ZONE_DOMAIN}/api/*",
)
COMPAT_DATE = "2026-03-01"


def build_auth_modes(email: str, key: str) -> list[dict[str, str]]:
    """Return candidate Cloudflare auth header dicts in priority order."""
    clean_key = key.strip()
    clean_email = email.strip()
    is_hex37 = bool(re.fullmatch(r"[0-9a-fA-F]{37}", clean_key))
    global_hdr = {"X-Auth-Email": clean_email, "X-Auth-Key": clean_key}
    bearer_hdr = {"Authorization": f"Bearer {clean_key}"}
    if clean_email and is_hex37:
        return [global_hdr, bearer_hdr]
    if clean_email:
        return [bearer_hdr, global_hdr]
    return [bearer_hdr]


def build_worker_multipart(
    worker_source: str,
    compat_date: str = COMPAT_DATE,
    boundary: str = "----TorusPhysicsCfBoundary7f8a",
) -> tuple[bytes, str]:
    """Build multipart/form-data payload for ES module Worker upload."""
    meta = json.dumps(
        {"main_module": "worker.mjs", "compatibility_date": compat_date}
    )
    parts = [
        (
            f"--{boundary}\r\n"
            f'Content-Disposition: form-data; name="metadata"\r\n'
            f"Content-Type: application/json\r\n\r\n"
            f"{meta}\r\n"
        ),
        (
            f"--{boundary}\r\n"
            f'Content-Disposition: form-data; name="worker.mjs"; '
            f'filename="worker.mjs"\r\n'
            f"Content-Type: application/javascript+module\r\n\r\n"
            f"{worker_source}\r\n"
        ),
        f"--{boundary}--\r\n",
    ]
    body = "".join(parts).encode("utf-8")
    ctype = f"multipart/form-data; boundary={boundary}"
    return body, ctype


def compute_missing_routes(
    existing_patterns: list[str],
    desired_patterns: tuple[str, ...] = WORKER_ROUTES,
) -> list[str]:
    """Return Worker route patterns not yet registered on the zone."""
    have = {p.strip() for p in existing_patterns}
    return [pat for pat in desired_patterns if pat not in have]


class CfClient:
    """Minimal stdlib Cloudflare API v4 HTTP client."""

    def __init__(self, email: str, key: str) -> None:
        self._modes = build_auth_modes(email, key)
        self._active_idx = 0

    def request(
        self,
        method: str,
        path: str,
        json_body: dict[str, Any] | None = None,
        raw_body: bytes | None = None,
        content_type: str = "application/json",
    ) -> dict[str, Any]:
        payload = raw_body
        if json_body is not None:
            payload = json.dumps(json_body).encode("utf-8")
        last_err = ""
        indices = [self._active_idx] + [
            i for i in range(len(self._modes)) if i != self._active_idx
        ]
        for idx in indices:
            hdrs = dict(self._modes[idx])
            if payload is not None or method in ("POST", "PUT", "PATCH"):
                hdrs["Content-Type"] = content_type
            req = urllib.request.Request(
                f"{CF_API_BASE}{path}",
                data=payload,
                headers=hdrs,
                method=method,
            )
            try:
                with urllib.request.urlopen(req, timeout=30) as resp:
                    data = json.loads(resp.read().decode("utf-8"))
                self._active_idx = idx
                return data
            except urllib.error.HTTPError as exc:
                raw_err = exc.read().decode("utf-8", errors="replace")
                last_err = f"HTTP {exc.code} on {method} {path}: {raw_err[:280]}"
                if exc.code in (400, 401, 403) and len(self._modes) > 1:
                    continue
                raise RuntimeError(last_err) from exc
        raise RuntimeError(last_err)


def _ensure_dns_record(
    cf: CfClient,
    zone_id: str,
    existing: list[dict[str, Any]],
    rec_type: str,
    name: str,
    content: str,
    proxied: bool = True,
) -> str:
    for rec in existing:
        if rec.get("type") == rec_type and rec.get("name") == name:
            if rec.get("content") == content:
                if bool(rec.get("proxied")) == proxied:
                    return "kept"
                cf.request(
                    "PATCH",
                    f"/zones/{zone_id}/dns_records/{rec['id']}",
                    json_body={"proxied": proxied},
                )
                return "proxied"
    cf.request(
        "POST",
        f"/zones/{zone_id}/dns_records",
        json_body={
            "type": rec_type,
            "name": name,
            "content": content,
            "ttl": 1,
            "proxied": proxied,
        },
    )
    return "created"


def _verify_live_mcp(mcp_url: str) -> dict[str, Any]:
    body = json.dumps(
        {"jsonrpc": "2.0", "id": 1, "method": "tools/list", "params": {}}
    ).encode("utf-8")
    last_err = ""
    for _ in range(5):
        req = urllib.request.Request(
            mcp_url,
            data=body,
            headers={
                "Content-Type": "application/json",
                "User-Agent": "TorusPhysicsDeployer/1.0",
            },
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                parsed = json.loads(resp.read().decode("utf-8"))
            tools = parsed.get("result", {}).get("tools", [])
            return {"ok": True, "tools": [t["name"] for t in tools]}
        except Exception as exc:
            last_err = str(exc)
            time.sleep(2)
    return {"ok": False, "error": last_err}


def deploy_all(email: str, key: str, worker_path: Path) -> dict[str, Any]:
    cf = CfClient(email, key)
    accs = cf.request("GET", "/accounts?per_page=20").get("result", [])
    if not accs:
        raise RuntimeError("No Cloudflare accounts accessible with this credential")
    account_id = accs[0]["id"]

    sub_data = cf.request(
        "GET", f"/accounts/{account_id}/workers/subdomain"
    ).get("result") or {}
    subdomain = sub_data.get("subdomain")
    if not subdomain:
        for cand in ("torusphysics", f"torus-physics-{account_id[:6]}"):
            try:
                res = cf.request(
                    "PUT",
                    f"/accounts/{account_id}/workers/subdomain",
                    json_body={"subdomain": cand},
                )
                subdomain = (res.get("result") or {}).get("subdomain", cand)
                break
            except RuntimeError:
                continue
    if not subdomain:
        raise RuntimeError("Could not resolve or create workers.dev subdomain")

    worker_src = worker_path.read_text(encoding="utf-8")
    mp_body, mp_ctype = build_worker_multipart(worker_src)
    cf.request(
        "PUT",
        f"/accounts/{account_id}/workers/scripts/{SCRIPT_NAME}",
        raw_body=mp_body,
        content_type=mp_ctype,
    )
    cf.request(
        "POST",
        f"/accounts/{account_id}/workers/scripts/{SCRIPT_NAME}/subdomain",
        json_body={"enabled": True},
    )

    workers_dev_base = f"https://{SCRIPT_NAME}.{subdomain}.workers.dev"
    workers_dev_mcp = f"{workers_dev_base}/mcp"
    live_check = _verify_live_mcp(workers_dev_mcp)

    zone_summary: dict[str, Any] = {}
    try:
        zones = cf.request(
            "GET", f"/zones?name={ZONE_DOMAIN}"
        ).get("result") or []
        if zones:
            zone = zones[0]
        else:
            zone = cf.request(
                "POST",
                "/zones",
                json_body={
                    "name": ZONE_DOMAIN,
                    "account": {"id": account_id},
                    "type": "full",
                },
            ).get("result", {})
        zone_id = zone["id"]

        dns_status: dict[str, Any] = {}
        try:
            dns_existing = cf.request(
                "GET", f"/zones/{zone_id}/dns_records?per_page=100"
            ).get("result") or []
            dns_ops: list[str] = []
            for ip in GH_PAGES_A:
                st = _ensure_dns_record(
                    cf, zone_id, dns_existing, "A", ZONE_DOMAIN, ip, True
                )
                dns_ops.append(f"A:{ip}={st}")
            for ip6 in GH_PAGES_AAAA:
                st = _ensure_dns_record(
                    cf, zone_id, dns_existing, "AAAA", ZONE_DOMAIN, ip6, True
                )
                dns_ops.append(f"AAAA:{ip6}={st}")
            st_www = _ensure_dns_record(
                cf,
                zone_id,
                dns_existing,
                "CNAME",
                f"www.{ZONE_DOMAIN}",
                GH_WWW_CNAME,
                True,
            )
            dns_ops.append(f"CNAME:www={st_www}")

            cf.request(
                "PATCH",
                f"/zones/{zone_id}/settings/ssl",
                json_body={"value": "full"},
            )
            cf.request(
                "PATCH",
                f"/zones/{zone_id}/settings/always_use_https",
                json_body={"value": "on"},
            )
            dns_status = {
                "ssl_mode": "full",
                "always_use_https": "on",
                "dns_changes": dns_ops,
            }
        except Exception as dns_exc:
            dns_status = {"dns_warning": str(dns_exc)}

        routes_status: list[str] = []
        try:
            existing_routes = cf.request(
                "GET", f"/zones/{zone_id}/workers/routes"
            ).get("result") or []
            missing_pats = compute_missing_routes(
                [r.get("pattern", "") for r in existing_routes]
            )
            for pat in missing_pats:
                cf.request(
                    "POST",
                    f"/zones/{zone_id}/workers/routes",
                    json_body={"pattern": pat, "script": SCRIPT_NAME},
                )
            routes_status = [
                r.get("pattern", "")
                for r in (
                    cf.request("GET", f"/zones/{zone_id}/workers/routes").get(
                        "result"
                    )
                    or []
                )
            ]
        except Exception as routes_exc:
            routes_status = [f"error: {routes_exc}"]

        rum_status = "pending"
        try:
            rum_list = cf.request(
                "GET", f"/accounts/{account_id}/rum/site_info/list"
            ).get("result") or []
            has_rum = any(
                s.get("zone_tag") == zone_id
                or ZONE_DOMAIN in str(s.get("host", ""))
                for s in rum_list
            )
            if has_rum:
                rum_status = "already_active"
            else:
                cf.request(
                    "POST",
                    f"/accounts/{account_id}/rum/site_info",
                    json_body={"zone_tag": zone_id, "auto_install": True},
                )
                rum_status = "enabled"
        except Exception as rum_exc:
            rum_status = f"skipped: {rum_exc}"

        zone_summary = {
            "zone_id": zone_id,
            "zone_status": zone.get("status", "unknown"),
            "name_servers": zone.get("name_servers", []),
            **dns_status,
            "routes_configured": routes_status,
            "web_analytics": rum_status,
        }
    except Exception as zone_exc:
        zone_summary = {"zone_warning": str(zone_exc)}

    return {
        "account_id": account_id,
        "workers_dev_mcp_url": workers_dev_mcp,
        "workers_dev_openapi_url": f"{workers_dev_base}/openapi.json",
        "live_mcp_check": live_check,
        **zone_summary,
    }


def run_self_test() -> int:
    hex_key = "a" * 37
    modes_g = build_auth_modes("user@example.com", hex_key)
    assert "X-Auth-Key" in modes_g[0] and "Authorization" in modes_g[1]
    modes_t = build_auth_modes("", "tok_short_12345")
    assert len(modes_t) == 1 and modes_t[0]["Authorization"].startswith("Bearer")

    mp_body, mp_ctype = build_worker_multipart("export default {};")
    assert "multipart/form-data; boundary=" in mp_ctype
    mp_txt = mp_body.decode("utf-8")
    assert 'name="metadata"' in mp_txt
    assert "application/javascript+module" in mp_txt
    assert "export default {};" in mp_txt

    diff = compute_missing_routes([f"{ZONE_DOMAIN}/mcp"])
    assert f"{ZONE_DOMAIN}/mcp" not in diff
    assert f"{ZONE_DOMAIN}/openapi.json" in diff
    print("[CLOUDFLARE DEPLOYER SELF-TEST PASS]")
    return 0


def _read_wrangler_oauth_token() -> str:
    home = Path.home()
    cands = (
        home / "Library" / "Preferences" / ".wrangler" / "config" / "default.toml",
        home / ".wrangler" / "config" / "default.toml",
        home / ".config" / ".wrangler" / "config" / "default.toml",
    )
    for cfg in cands:
        if cfg.is_file():
            txt = cfg.read_text(encoding="utf-8")
            m = re.search(r'oauth_token\s*=\s*"([^"]+)"', txt)
            if m:
                return m.group(1).strip()
    raise SystemExit("Wrangler OAuth config with oauth_token not found")


def main() -> int:
    ap = argparse.ArgumentParser(description="Cloudflare API v4 Torus deployer")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--use-wrangler-oauth", action="store_true")
    ap.add_argument("--key-file", type=Path)
    ap.add_argument("--email-file", type=Path)
    args = ap.parse_args()

    if args.self_test:
        return run_self_test()
    if args.use_wrangler_oauth:
        key = _read_wrangler_oauth_token()
        email = ""
    else:
        if not args.key_file or not args.key_file.is_file():
            raise SystemExit(
                "--key-file or --use-wrangler-oauth is required for deployment"
            )
        key = args.key_file.read_text(encoding="utf-8").strip()
        email = ""
        if args.email_file and args.email_file.is_file():
            email = args.email_file.read_text(encoding="utf-8").strip()

    worker_path = Path(__file__).resolve().parent / "src" / "worker.mjs"
    result = deploy_all(email, key, worker_path)
    print(json.dumps(result, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
