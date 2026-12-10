"use strict";

const languageKey = "torus-physics-language";
function saveLanguage(lang) {
  try { localStorage.setItem(languageKey, lang); } catch { /* Storage can be disabled. */ }
}
function initialLanguage() {
  const requested = new URLSearchParams(location.search).get("lang");
  if (requested === "pl" || requested === "en") {
    saveLanguage(requested);
    return requested;
  }
  try { return localStorage.getItem(languageKey) === "pl" ? "pl" : "en"; }
  catch { return "en"; }
}

// Preserve Lean statements, indentation and source line numbers while omitting prose comments.
// Lean block comments can nest and comment markers inside string literals belong to the code.
function proofExcerpt(source) {
  let depth = 0, quoted = false;
  const lines = [];
  for (const line of source.split("\n")) {
    const prefix = line.match(/^\s*\d+ \| ?/)?.[0] || "";
    const body = line.slice(prefix.length);
    let code = "";
    for (let i = 0; i < body.length; i++) {
      const pair = body.slice(i, i + 2);
      if (quoted) {
        code += body[i];
        if (body[i] === "\\" && i + 1 < body.length) code += body[++i];
        else if (body[i] === '"') quoted = false;
      } else if (pair === "/-") {
        if (!depth) code += " ";
        depth++; i++;
      } else if (depth && pair === "-/") {
        depth--; i++;
      } else if (!depth) {
        if (pair === "--") break;
        if (body[i] === '"') quoted = true;
        code += body[i];
      }
    }
    if (code.trim()) lines.push(prefix + code.trimEnd());
  }
  return lines.join("\n");
}
