# `LekcjaModulo` — Lean 4 (`v4.37.0-rc1`) + Mathlib Formal Core (`0 sorry`)

Formal verification core of **Torus Physics / Lekcja modulo** (`43` modules + `4` Apache-2.0 Hasse–Davenport lifting modules from `epsilon_FML`).

## Verification Commands / Polecenia Weryfikacji

```bash
cd LekcjaModulo
lake build
lake env lean narzedzia/GrafAktualny.lean
```

From the repository root / Z katalogu głównego repozytorium:

```bash
./verify.sh --fast
```

## Provenance & Licenses / Proweniencja i Licencje
- Author modules (`LekcjaModulo/*`): **Apache-2.0** ([`../LICENSE`](../LICENSE)).
- External modules (`LanglandsFirstMainLemma/*`): by Fukuhiro Ueda (`epsilon_FML`, **Apache-2.0**, pinned in [`LanglandsFirstMainLemma/provenance.json`](LanglandsFirstMainLemma/provenance.json)).
- Complete proof graph links: [`../graph/PROOF_GRAPH_EN_PL.md`](../graph/PROOF_GRAPH_EN_PL.md) & interactive viewer at **https://torusphysics.com**.
