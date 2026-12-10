# Odtworzenie audytu

Polecenia poniżej zakładają powłokę Bash albo Zsh, Git, elan/Lake dla wersji z pliku `lean-toolchain` oraz Python z NumPy i pytest. Uruchom je w **katalogu raportu** zawierającym ten podkatalog `dowody`. Narzędzia `leanexport` i `nanoda_bin` były dostępne w środowisku przypiętej dystrybucji Lean. System, wersje, skróty programów i dziewięć rewizji bibliotek zawiera [zapis środowiska](srodowisko.log).

## Wydanie, graf i obliczenia

```bash
set -e
set -o pipefail
audit_dir="$PWD/dowody"
audit_tmp=$(mktemp -d)
git clone https://github.com/fiedorowiczsz-eng/torus-physics.git "$audit_tmp/torus"
cd "$audit_tmp/torus"
git checkout --detach e3ad3d660cae33be22b6cb31fa6c70b7de8987f5
cd lean4
lake exe cache get
cd ..
./verify.sh
python3 "$audit_dir/sprawdz_graf.py" "$PWD"
python3 "$audit_dir/przelicz.py" "$PWD"
cd lean4
lake env lean narzedzia/GrafAktualny.lean
git diff --exit-code -- narzedzia/graf-aktualny-lean.json
```

Skrypt grafu zapisuje swój wynik obok siebie w `krawedzie-129.json`. Opcjonalny drugi argument to katalog prywatnej książki zawierający `wydanie-przyczynowe/`. Bez prywatnych źródeł dostępne pozostają sprawdzenia dotyczące całego wydania publicznego. `lake exe cache get` pobiera binaria zależności Mathlib. Pierwsze budowanie projektu będzie potrzebować pamięci, czasu i miejsca na dysku. [Audyt statyczny](graf.log) · [Test obliczeń](przeliczenia.log) · [Przebieg standardowy](weryfikacja.log)

W lokalnym audycie pierwsze budowanie bez artefaktów projektu zostało przerwane przy dużej presji pamięci. Przy ukończonym przebiegu Lake korzystał z pamięci podręcznej istniejącej kopii książki. Porównanie źródeł wskazało 79 zgodnych bajtowo plików Lean spośród 87, z różnicami w siedmiu fasadach i module zbiorczym. Lake ponownie budował zmienione moduły z publicznych źródeł. Niezależnie wykonano replay termów projektu oraz podane poniżej eksporty do innego jądra. Pełne budowanie publicznego wydania z pustego cache projektu na oddzielnej maszynie byłoby dodatkową kontrolą pochodzenia artefaktów. [Przerwany zimny przebieg](kompilacja-zimna-czesciowa.log) · [Porównanie źródeł](pochodzenie-cache.log)

## Dodatkowe dowody

Z katalogu `lean4` ukończonego wydania, przy zachowaniu zmiennych powyżej, można sprawdzić siedem samodzielnych dodatków, w tym uzupełnienie o równoważności sfery niebieskiej i kubitu.

```bash
for file in DomkniecieE03 KlinOsiagalny MostE108 SkolemJednoPrzejscie KontrmodeleFizyki LokalneAGlobalne NieboIKubit
do
  lake env lean "$audit_dir/$file.lean"
done
```

Osobny dodatek MostGRH wymaga oryginalnego pliku typów zewnętrznej formalizacji RH/GRH. Polecenia pobierają dokładnie określoną wersję i sprawdzają jej SHA-256. Plik ten zawiera definicje zdań. Dołączenie zewnętrznego dowodu wymagałoby zbudowania także jego implementacji i zastosowania twierdzenia `LFunction_eq_zero_re_of_isPrimitive`.

```bash
adapter_dir="$audit_tmp/adapter"
mkdir -p "$adapter_dir"
curl -fsSL https://raw.githubusercontent.com/leanprover-community/riemann-hypothesis/d27f71347abceb76cd37dc8a5fccbe556ec2be90/src/Statements.lean -o "$adapter_dir/Statements.lean"
python3 - "$adapter_dir/Statements.lean" <<'PY'
import hashlib, pathlib, sys
assert hashlib.sha256(pathlib.Path(sys.argv[1]).read_bytes()).hexdigest() == '3ab58a3af2384def08e6f71531c33939a83a1408e31ac5b0e75bf4afa488a463'
PY
lake env sh -c 'cd "$1" && lean -o Statements.olean Statements.lean && LEAN_PATH="$PWD:$LEAN_PATH" lean "$2"' _ "$adapter_dir" "$audit_dir/MostGRH.lean"
```

Konstrukcja osiągalnego klina adaptuje fragmenty wydania Szymona Fiedorowicza. Do pakietu dołączono [licencję kodu źródłowego](LICENSE-upstream.txt).

## Inne jądro

Najpełniejszą kontrolą całego publicznego grafu jest jedno wywołanie ze 166 różnymi celami eksportu. Skrypt bierze 129 nazw wprost z grafu, a nazwy 28 twierdzeń głównych i 9 kalibracji z dołączonego logu wydania. Eksporter domyślnie odrzuca brakujące nazwy. Z tymczasowego pliku o rozmiarze około 859 MB checker odtwarza ich wspólne zależności. W naszym przebiegu zaakceptował wszystkie 94 658 deklaracji. [Wynik zbiorczy](nanoda-pelny-graf.log)

```bash
python3 "$audit_dir/sprawdz_wszystkich_swiadkow.py" "$audit_tmp/torus"
```

Przykłady używają tych samych nazw modułów i deklaracji, które były przedmiotem kontroli. Każdy eksport zawiera zależności konkretnego twierdzenia. Konfiguracja odrzuca aksjomaty spoza wskazanej trójki standardowej. Parametr `pp_output_path` na systemie uniksowym kieruje opcjonalny wydruk do `/dev/null`.

```bash
check_declaration () {
  lake env leanexport "$1" -- "$2" | lake env nanoda_bin "$audit_dir/nanoda.json"
}

check_declaration LekcjaModulo.Czesc3 LekcjaModulo.Czesc3.III_12_18
check_declaration TorusPhysics.CompactionCore TorusPhysics.CompactionCore.arithmetic_wedge_iff_effective_abc
check_declaration TorusPhysics.Main TorusPhysics.Main.main_goal_01_skolem_sl2z
check_declaration TorusPhysics.Branch3_EmergentPhysics.MatrixHilbertAndTsirelson LekcjaModulo.FizykaNoweMosty.twierdzenie_cirelsona_operatorowe
check_declaration TorusPhysics.Branch3_EmergentPhysics.ClockGravityPPNAndShadow LekcjaModulo.FizykaNoweMosty.cien_yilmaza_pasmo_procentowe_463
check_declaration LekcjaModulo.GrafPokrycWynikan LekcjaModulo.GrafPokrycWynikan.most_weil_fp_pelna_hipoteza_riemanna
```

Tryb domyślny SafeVerify importuje `TorusPhysics.Main` i `LekcjaModulo`, znajduje granice i buduje domknięcie zależności wybranych deklaracji. Flaga `--all` przekazuje do replay wszystkie bezpieczne deklaracje projektu znalezione w tym środowisku. Biblioteki zewnętrzne są bazą replay C++. Na GitHubie zadanie `audit-and-engine` uruchamia tylko `./verify.sh --fast`. [Workflow przypiętej rewizji](https://github.com/fiedorowiczsz-eng/torus-physics/blob/e3ad3d660cae33be22b6cb31fa6c70b7de8987f5/.github/workflows/verify.yml) · [Zakończony przebieg GitHub](https://github.com/fiedorowiczsz-eng/torus-physics/actions/runs/48587081369/job/149296491281)

## Dwa rozszerzone sprawdzenia poza grafem

W standardowym przebiegu SafeVerify zakończył replay 1144 deklaracji, a niezależne jądro nanoda potwierdziło 94 658 deklaracji dla 166 korzeni. Poniższe dwa polecenia obejmują szersze zbiory. Uruchom je kolejno z katalogu `lean4`.

```bash
lake env .lake/build/bin/safeverify --all
python3 "$audit_dir/sprawdz_wszystkich_swiadkow.py" "$audit_tmp/torus" --wszystkie-nazwane
```

Na komputerze audytowym z 16 GB RAM przerwałem oba rozszerzone przebiegi przed uzyskaniem werdyktu. W szczycie odnotowano ponad 13 GB zajętego swap i około 10 GiB wolnego miejsca na partycji. C++ zgłosił 5263 deklaracje na wejściu. W drugim przebiegu eksporter poprawnie zapisał 979 799 092 bajty dla 2556 nazwanych deklaracji. Ostatnim komunikatem nanoda wymaganym przez skrypt jest `Checked … declarations with no errors`. Został zwrócony dla 166 korzeni. Dla 2556 korzeni odnotowano zakończenie sygnałem. [Próba C++](replay-all.log) · [Próba Rust](nanoda-pelny-eksport.log)

## Sfera niebieska, kubit i operator Diraca

Z katalogu `lean4` można sprawdzić w nanoda wszystkie osiem wskazanych deklaracji suplementu oraz twierdzenie o hamiltonianie Diraca z wydania. Eksporter przesyła również zależności. Poniższe polecenie zakłada zmienną `audit_dir` ustawioną wcześniej na katalog dowodów.

```bash
proof_tmp=$(mktemp -d)
lake env lean -R "$audit_dir" -o "$proof_tmp/NieboIKubit.olean" "$audit_dir/NieboIKubit.lean"
lake env bash -c '
  set -e -o pipefail
  export LEAN_PATH="$1:$LEAN_PATH"
  roots=()
  for name in kubitNiebo relacja_ilorazu rowne_dokladnie_do_fazy obraz_przyszlego_stozka minkowski_i_born filtr_zmienia_przejscie wspolna_macierz zgodnosc_dzialania
  do
    roots+=("AudytWave2.NieboIKubit.$name")
  done
  roots+=(LekcjaModulo.FizykaStaleZjawiska.rownanie_diraca_kwadrat_widmo_i_chiralnosc)
  leanexport NieboIKubit TorusPhysics.Branch3_EmergentPhysics.KramersDiracHiggsAndTopology -- "${roots[@]}" | nanoda_bin "$2/nanoda.json"
' _ "$proof_tmp" "$audit_dir"
```
