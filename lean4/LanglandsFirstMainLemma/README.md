# Hasse–Davenport: źródło zewnętrzne

Te cztery moduły autorstwa Fukuhiro Uedy pochodzą z repozytorium [epsilon_FML](https://github.com/fukubillueda-web/epsilon_FML), commit `b91ad93900a5e6d9207a4e6166ac94bb3bbcf3ed`. Zachowano oryginalną przestrzeń nazw i licencję Apache 2.0 (plik LICENSE). Nie są to autorskie moduły książki.

`provenance.json` zawiera przypięte źródła i SHA-256, a `port.patch` dokładne zmiany zgodności z Lean/Mathlib książki. Alias śladu i normy przepisano z sekcji TraceNorm oryginalnego LocalField/ResidueField.lean. Usunięto importy niepotrzebnej teorii ciał lokalnych. Matematyczny kontrakt Hasse–Davenport pozostał bez zmian.

Weryfikacja w projekcie książki: `lake build LanglandsFirstMainLemma.FiniteField.HasseDavenportLift`. Pełny eksport aksjomatów: `lake env lean narzedzia/GrafAktualny.lean` po `lake build`. Zewnętrzne deklaracje są wydzielone od książkowych.
