'use strict';

const params = new URLSearchParams(location.search);
const lang = initialLanguage();
const t = (en, pl) => lang === 'pl' ? pl : en;
const titles = {
  protocol: t('Verification protocol', 'Protokół weryfikacji'),
  transitions: t('Transitions', 'Przejścia'),
  modules: t('Lean modules', 'Moduły Lean'),
  research: t('Research', 'Badania'),
};
const doc = Object.hasOwn(titles, params.get('doc')) ? params.get('doc') : 'protocol';
const repo = 'https://github.com/fiedorowiczsz-eng/torus-physics/blob/wave-2.1-unified-atlas/';
const content = document.getElementById('content');

function el(tag, ...children) {
  const node = document.createElement(tag);
  node.append(...children);
  return node;
}
function link(href, label) {
  const a = el('a', label);
  a.href = href;
  return a;
}
function readerURL(view, language = lang, hash = '') {
  return `reader.html?doc=${view}&lang=${language}${hash}`;
}
function section(parent, id, label) {
  const s = el('section', el('h2', label));
  s.id = id;
  parent.append(s);
  return s;
}
function rich(tag, text) {
  return el(tag, ...text.split('`').map((part, i) => i % 2 ? el('code', part) : part));
}
function paragraph(parent, text) { parent.append(rich('p', text)); }
function sources(parent, items) {
  const list = el('ul');
  list.className = 'links';
  for (const [path, label, format] of items) {
    list.append(el('li', link(repo + path, `${label} (${format})`)));
  }
  parent.append(list);
}
function toc(parent, items) {
  const nav = el('nav');
  nav.className = 'toc';
  nav.ariaLabel = t('In this document', 'Spis treści dokumentu');
  for (const [id, label] of items) nav.append(link('#' + id, label));
  parent.append(nav);
}
function codeBlock(text) { return el('pre', el('code', text)); }
function setNavigation() {
  document.documentElement.lang = lang;
  document.title = `${titles[doc]} · Torus Physics`;
  document.getElementById('title').textContent = titles[doc];
  document.getElementById('home').href = `index.html?lang=${lang}`;
  document.getElementById('skip').textContent = t('Skip to document', 'Przejdź do treści dokumentu');
  document.getElementById('top').textContent = t('Back to document title ↑', 'Wróć do tytułu dokumentu ↑');
  const documents = document.getElementById('documents');
  documents.ariaLabel = t('Documents', 'Dokumenty');
  for (const [key, title] of Object.entries(titles)) {
    const a = link(readerURL(key), title);
    if (key === doc) a.setAttribute('aria-current', 'page');
    documents.append(a);
  }
  const languages = document.getElementById('languages');
  languages.ariaLabel = t('Language', 'Język');
  for (const language of ['en', 'pl']) {
    const a = link(readerURL(doc, language, location.hash), language.toUpperCase());
    a.ariaLabel = language === 'en' ? t('English', 'Angielski') : t('Polish', 'Polski');
    a.lang = lang;
    a.hreflang = language;
    if (language === lang) a.setAttribute('aria-current', 'page');
    languages.append(a);
  }
  window.addEventListener('hashchange', () => {
    for (const a of languages.children) a.href = readerURL(doc, a.hreflang, location.hash);
  });
}

const safeguards = [
  [t('Use of hypotheses', 'Użycie przesłanek'), t(
    '`SafeVerify` runs `checkSafeguardA` on public theorems in the audited modules. For an explicit, non-dependent hypothesis of type `Prop`, the checker inspects the proof term and rejects the theorem if the binder goes unused.',
    '`SafeVerify` uruchamia `checkSafeguardA` dla publicznych twierdzeń w kontrolowanych modułach. Dla jawnej, niezależnej od dalszych argumentów przesłanki typu `Prop` sprawdza term dowodu. Odrzuca twierdzenie, jeśli dowód pomija tę przesłankę.')],
  [t('Declarations and names', 'Deklaracje i nazewnictwo'), t(
    'In authored `LekcjaModulo.*` and `TorusPhysics.*` modules, SafeVerify rejects custom `structure`, `class` and `inductive` declarations. The naming audit distinguishes open `Conjecture_*` definitions, `Goal_*` targets and partial `*Corridor*` results. The protocol requires at least 9 calibrations, 28 targets and 7 explicit conjectures.',
    'W autorskich modułach `LekcjaModulo.*` i `TorusPhysics.*` SafeVerify odrzuca własne deklaracje `structure`, `class` i `inductive`. Audyt nazw rozróżnia otwarte hipotezy `Conjecture_*`, cele `Goal_*` i częściowe wyniki `*Corridor*`. Protokół wymaga co najmniej 9 kalibracji, 28 celów i 7 jawnych hipotez.')],
  [t('Numerical fits and import direction', 'Dopasowania liczbowe i kierunek importów'), t(
    'The audit keeps Category B numerical fits in the numerical engine, outside `Spec.lean`. Leaf modules cannot import the umbrella `LekcjaModulo` or `TorusPhysics`. Each edge must carry a valid `typ` (`bezwarunkowe`, `domino` or `bridge`).',
    'Dopasowania liczbowe kategorii B mają swoje testy w silniku numerycznym, poza `Spec.lean`. Moduły podrzędne nie mogą importować zbiorczych modułów `LekcjaModulo` lub `TorusPhysics`. Każda krawędź musi mieć poprawny `typ` (`bezwarunkowe`, `domino` lub `bridge`).')],
  [t('Frozen specification', 'Zamrożona specyfikacja'), t(
    '`lean4/TorusPhysics/Spec.lean` imports only `Lean` and `Mathlib.*`. The audit checks its SHA-256 against `Spec.lean.sha256` and checks the published mirror `docs/Spec.lean`.',
    '`lean4/TorusPhysics/Spec.lean` importuje wyłącznie `Lean` i `Mathlib.*`. Audyt porównuje skrót SHA-256 z `Spec.lean.sha256` i sprawdza opublikowaną kopię `docs/Spec.lean`.')],
  [t('Kernel replay', 'Ponowne sprawdzenie przez jądro'), t(
    '`SafeVerify` discovers the public calibrations and `Goal_*` declarations in `Spec`, pairs the goals with proofs in `Main`, and tracks private dependencies by module. It releases the full environment before replaying the extracted declarations in a clean Mathlib environment with the C++ kernel. An independent Rust implementation, `nanoda_lib`, checks exported declarations.',
    '`SafeVerify` wyszukuje publiczne kalibracje i deklaracje `Goal_*` w `Spec`, przypisuje celom dowody z `Main` i śledzi prywatne zależności według modułu. Zwalnia pełne środowisko, zanim jądro C++ ponownie sprawdzi wydzielone deklaracje w czystym środowisku Mathlib. Niezależna implementacja w języku Rust, `nanoda_lib`, sprawdza wyeksportowane deklaracje.')],
  [t('Graph labels and theorem statements', 'Etykiety grafu i treść twierdzeń'), t(
    'The audit classifies each edge as `dedukcja`, `warunkowa`, `most_strukturalny`, `model_fizyczny` or `kalibracja_kontrprzyklad`. It compares `wypowiedz_lean` verbatim with `graf-aktualny-lean.json` and checks numerical claims in labels. For example, the Lean value at `j(1/5)` is `148176/25 = 5927.04`.',
    'Audyt przypisuje krawędzi jedną z relacji `dedukcja`, `warunkowa`, `most_strukturalny`, `model_fizyczny` lub `kalibracja_kontrprzyklad`. Porównuje `wypowiedz_lean` znak po znaku z `graf-aktualny-lean.json` i sprawdza wartości liczbowe w etykietach. Na przykład wartość `j(1/5)` w Lean wynosi `148176/25 = 5927.04`.')],
];
function renderProtocol() {
  paragraph(content, t('The protocol checks how the project goes from a fixed statement to a kernel-checked proof. For example, a calibration proves `¬ NaiveLinearAbc` using Reyssat’s triple. The exact statements accepted by the project are recorded in `Spec.lean`.',
    'Protokół opisuje drogę od ustalonej tezy do dowodu sprawdzonego przez jądro Lean. Jedna z kalibracji wykorzystuje trójkę Reyssata do wykazania `¬ NaiveLinearAbc`. Dokładną treść tez przyjętych w projekcie zapisano w `Spec.lean`.'));
  sources(content, [['PROOF_PROTOCOL.md', t('Original protocol', 'Oryginał protokołu'), 'EN · Markdown']]);
  const entries = safeguards.map(([name], i) => [String.fromCharCode(65 + i), name]);
  toc(content, entries.map(([id]) => [id, t('Safeguard ', 'Reguła ') + id]));
  safeguards.forEach(([name, text], i) => {
    const id = entries[i][0];
    const s = section(content, id, `${id} · ${name}`);
    paragraph(s, text);
    if (id === 'D') s.append(codeBlock('80e6231573f7f4ceab64896d3b6632e0df3a6e01737558ef469eb36825761a3f'));
  });
  const run = section(content, 'verification', t('Run the checks', 'Uruchomienie weryfikacji'));
  paragraph(run, t('From the repository root, the fast command runs the audit and numerical tests. The following Lean commands build the libraries and run the C++ kernel replay.', 'Pierwsze polecenie uruchamia audyt i testy numeryczne z głównego katalogu repozytorium. Kolejne budują biblioteki i uruchamiają ponowne sprawdzenie przez jądro C++.'));
  run.append(codeBlock('./verify.sh --fast\ncd lean4\nlake -q --log-level=error build LekcjaModulo TorusPhysics safeverify\nlake env .lake/build/bin/safeverify'));
  sources(run, [['lean4/TorusPhysics/Spec.lean', 'Spec.lean', 'Lean 4'], ['lean4/TorusPhysics/Spec.lean.sha256', 'Spec.lean.sha256', 'SHA-256'], ['lean4/narzedzia/SafeVerify.lean', 'SafeVerify.lean', 'Lean 4'], ['scripts/audit_ssot.py', 'audit_ssot.py', 'Python']]);
}

const relation = {
  dedukcja: t('Deduction', 'Dedukcja'),
  warunkowa: t('Conditional implication', 'Implikacja warunkowa'),
  most_strukturalny: t('Structural correspondence', 'Związek strukturalny'),
  model_fizyczny: t('Physical model', 'Model fizyczny'),
  kalibracja_kontrprzyklad: t('Calibration or counterexample', 'Kalibracja lub kontrprzykład'),
};
function transition(edge) {
  const entry = el('article', el('h3', `${edge.id} · ${edge['etykieta_' + lang]}`));
  entry.className = 'entry';
  entry.id = edge.id;
  const suffix = lang === 'en' ? '_en' : '';
  const direction = edge.bidirectional ? ' ↔ ' : ' → ';
  const meta = el('p', relation[edge.relacja], ' · ', edge['z_tytul' + suffix], direction, edge['do_tytul' + suffix]);
  meta.className = 'meta';
  entry.append(meta, rich('p', edge['opis_' + lang]));
  const a = link(`${repo}${edge.plik}#L${edge.linia}`, el('code', edge.twierdzenie));
  a.append(` (Lean 4, ${t('line', 'wiersz')} ${edge.linia})`);
  entry.append(el('p', a));
  const details = el('details', el('summary', t('Statement and proof excerpt', 'Treść twierdzenia i fragment dowodu')));
  details.append(codeBlock(edge.wypowiedz_lean), codeBlock(proofExcerpt(edge.kod_dowodu)));
  entry.append(details);
  return entry;
}
function renderTransitions(graph) {
  const edges = graph.krawedzie;
  paragraph(content, t(`The atlas records ${edges.length} links between ${graph.wezly.length} nodes. Each entry gives the relation, the source and destination, and the Lean declaration cited as its witness. Its statement gives the exact hypotheses and conclusion.`,
    `Atlas opisuje ${edges.length} przejść między ${graph.wezly.length} węzłami. Przy każdym podajemy rodzaj relacji, węzeł początkowy i końcowy oraz deklarację Lean wskazaną jako świadek. W treści twierdzenia można odczytać dokładne założenia i wniosek.`));
  sources(content, [['TRANSITIONS.md', t('Original transition guide', 'Oryginalny przewodnik po przejściach'), 'EN · Markdown'], ['docs/proof_graph_ssot.json', t('Graph data', 'Dane grafu'), 'EN/PL · JSON']]);
  const downloads = el('p',
    link(lang === 'pl' ? 'proof_graph_poster.pl.svg' : 'proof_graph_poster.svg', t('Graph poster (SVG)', 'Plakat grafu (SVG)')),
    ' · ',
    link(lang === 'pl' ? 'PROOF_GRAPH.pl.md' : 'PROOF_GRAPH.md', t('Transition list (Markdown)', 'Wykaz przejść (Markdown)')));
  content.append(downloads);
  const groups = [];
  for (let i = 0; i < edges.length; i += 20) {
    const group = edges.slice(i, i + 20);
    groups.push({ id: `group-${group[0].id}`, label: `${group[0].id}–${group.at(-1).id}`, group });
  }
  toc(content, groups.map(({id, label}) => [id, label]));
  for (const {id, label, group} of groups) {
    const s = section(content, id, label);
    s.append(...group.map(transition));
  }
}

const entryModules = [
  ['Part1_Geometry3DMandelbrot', t('Modular turn, torus and cardioid', 'Obrót modularny, torus i kardioida')],
  ['Part2_ArithmeticCRT', t('Prime windings and the Chinese remainder theorem', 'Nawinięcia pierwsze i chińskie twierdzenie o resztach')],
  ['Part3_OperatorAtlasWeilRH', t('Operators and the zeta function over a finite field', 'Operatory i funkcja dzeta nad ciałem skończonym')],
  ['Part4_DominoAndMathPhysicsBridge', t('Arithmetic implications and links to physics', 'Implikacje arytmetyczne i związki z fizyką')],
  ['Part5_QuantumHopfSpacetime', t('Quantum correlations, the Hopf map and spacetime', 'Korelacje kwantowe, odwzorowanie Hopfa i czasoprzestrzeń')],
  ['Part6_GaugeSkyrmeAtomsGravity', t('Gauge fields, atoms and gravity', 'Pola cechowania, atomy i grawitacja')],
  ['Part7_MillenniumAndEmergentConstants', t('Millennium problems and physical constants', 'Problemy milenijne i stałe fizyczne')],
];
function moduleLink(name) {
  return link(`${repo}lean4/${name.replaceAll('.', '/')}.lean#L1`, el('code', name));
}
function renderModules(graph) {
  const names = graph.moduly_lean;
  const witnesses = new Map();
  for (const edge of graph.krawedzie) {
    if (!witnesses.has(edge.modul)) witnesses.set(edge.modul, []);
    witnesses.get(edge.modul).push(edge);
  }
  paragraph(content, t(`Seven thematic entry modules introduce the library. The catalogue below lists the ${names.length} modules in the graph’s module index. Follow an edge number to read the witness associated with that module.`,
    `Siedem modułów tematycznych wprowadza w strukturę biblioteki. Dalej znajduje się katalog ${names.length} modułów z indeksu grafu. Numer przejścia prowadzi do twierdzenia pochodzącego z danego modułu.`));
  sources(content, [['LEAN_MODULES.md', t('Original module map', 'Oryginalna mapa modułów'), 'EN · Markdown'], ['docs/proof_graph_ssot.json', t('Graph data', 'Dane grafu'), 'EN/PL · JSON']]);
  const entryTitle = t('Thematic entry modules', 'Moduły tematyczne');
  const indexTitle = t('Module index from the graph', 'Indeks modułów z grafu');
  toc(content, [['entry', entryTitle], ['catalogue', indexTitle]]);
  const first = section(content, 'entry', entryTitle);
  const entries = el('ul');
  for (const [part, label] of entryModules) entries.append(el('li', label, ' · ', moduleLink('TorusPhysics.' + part)));
  first.append(entries);
  const index = section(content, 'catalogue', indexTitle);
  const list = el('ul');
  for (const name of [...names].sort()) {
    const li = el('li', moduleLink(name));
    li.className = 'module';
    li.id = name;
    if (witnesses.has(name)) {
      const p = el('p', t('Transitions · ', 'Przejścia · '));
      p.className = 'meta';
      witnesses.get(name).forEach((edge, i) => {
        if (i) p.append(', ');
        p.append(link(readerURL('transitions', lang, '#' + edge.id), edge.id));
      });
      li.append(p);
    }
    list.append(li);
  }
  index.append(list);
}

function renderResearch() {
  const paper1 = t('A single-pass zero test for unimodular recurrences', 'Jednoprzebiegowy test zera dla rekurencji unimodularnych');
  const paper2 = t('Local lifts and global Leibniz derivatives', 'Lokalne podniesienia i globalne pochodne Leibniza');
  const audit = t('Wave 2.0 scientific audit', 'Audyt naukowy Wave 2.0');
  const gravity = t('Quantum gravity', 'Grawitacja kwantowa');
  paragraph(content, t('The two Wave 2.1 papers develop arithmetic results identified in the Wave 2.0 audit. A separate report follows the physical assumptions from the clock model to quantum states and detector readouts.',
    'Dwa artykuły Wave 2.1 rozwijają wyniki arytmetyczne wskazane w audycie Wave 2.0. Osobny raport śledzi założenia fizyczne prowadzące od modelu zegara do stanów kwantowych i odczytów detektora.'));
  const programme = t('One turn. What follows from it?', 'Jeden obrót. Co z niego wynika?');
  toc(content, [['primordial', programme], ['paper1', 'Skolem'], ['paper2', 'Pasten'], ['audit', t('Audit', 'Audyt')], ['qg', gravity]]);
  const start = section(content, 'primordial', programme);
  paragraph(start, t('With an origin and period `T > 0`, a coordinate has a unique decomposition `x = nT + r` with `0 ≤ r < T`. Measuring the phase alone loses n. A second construction fixes a basis of a rank-two module over a commutative ring. Its normalized alternating bilinear form is uniquely the determinant Ω. The research programme asks what extra maps and laws would connect these constructions to a measurable clock.',
    'Po ustaleniu początku i okresu `T > 0` współrzędna ma jednoznaczny rozkład `x = nT + r`, gdzie `0 ≤ r < T`. Odczyt samej fazy traci informację o n. Druga konstrukcja ustala bazę modułu rzędu dwa nad pierścieniem przemiennym. Znormalizowana dwuliniowa forma alternująca jest w nim jednoznacznie wyznaczona jako wyznacznik Ω. Program badań pyta o dodatkowe odwzorowania i prawa, które połączyłyby obie konstrukcje z odczytem fizycznego zegara.'));
  sources(start, [[`research/primordial-object/${lang.toUpperCase()}.md`, t('Original research programme', 'Oryginał programu badań'), `${lang.toUpperCase()} · Markdown`], ['lean4/TorusPhysics/CompactionCore.lean#L37', 'canonicalWedge_rigidity', 'Lean 4']]);
  const one = section(content, 'paper1', paper1);
  paragraph(one, t('For an integer recurrence `u(n+2) = a·u(n+1) + b·u(n)` of order two with `b ∈ {−1, 1}`, when can the search for a zero stop? The paper gives an explicit bound B. Its proof treats the real-root and periodic cases, including elliptic periods 3, 4 and 6.',
    'Kiedy można zakończyć poszukiwanie zera w całkowitej rekurencji rzędu dwa `u(n+2) = a·u(n+1) + b·u(n)` ze współczynnikiem `b ∈ {−1, 1}`? Artykuł podaje jawną granicę B. Dowód obejmuje przypadki pierwiastków rzeczywistych i przypadki okresowe, w tym okresy eliptyczne 3, 4 i 6.'));
  one.append(codeBlock('B = 6 + |a|·|u₀| + |b|·(|u₁| + (|a| + |b|)·|u₀|)²'));
  paragraph(one, t('`czyZeroSkolemJednoPrzejscie_iff` proves that the Boolean scanner returns true exactly when a zero occurs at some natural index. Carrying two successive values takes O(B) recurrence steps. B can grow quadratically with the magnitude of the starting values, so this step count alone gives no polynomial bound in the input bit length.',
    '`czyZeroSkolemJednoPrzejscie_iff` dowodzi, że skaner zwraca prawdę dokładnie wtedy, gdy pod pewnym indeksem naturalnym występuje zero. Algorytm przechowuje dwie kolejne wartości i wykonuje O(B) kroków rekurencji. B może rosnąć kwadratowo z wielkością wartości początkowych, więc sama liczba kroków nie daje wielomianowego ograniczenia względem liczby bitów wejścia.'));
  sources(one, [['papers/PAPER1_UNIMODULAR_SKOLEM.md', t('Original paper', 'Oryginał artykułu'), 'EN · Markdown'], ['papers/paper1_unimodular_skolem_lean4.tex', t('Manuscript', 'Rękopis'), 'EN · LaTeX'], ['lean4/TorusPhysics/Branch1_CarryFree/SkolemSL2Z.lean#L569', 'czyZeroSkolemJednoPrzejscie_iff', 'Lean 4']]);
  const two = section(content, 'paper2', paper2);
  paragraph(two, t('Given positive coprime a, b and c = a + b, which values can the determinant `W = a·d_b − b·d_a` attain? Local lifts satisfying the radical divisibility and addition conditions give precisely `(abc/rad(abc))ℤ`. Global integer Leibniz derivatives with `d(a) + d(b) = d(c)` produce an ideal determined by the prime weights in a, b and c.',
    'Dla dodatnich, względnie pierwszych a, b i sumy c = a + b pytamy, jakie wartości przyjmuje wyznacznik `W = a·d_b − b·d_a`. Lokalne podniesienia spełniające warunki podzielności przez odpowiednie czynniki oraz warunek dodawania dają dokładnie `(abc/rad(abc))ℤ`. Globalne całkowite pochodne Leibniza spełniające `d(a) + d(b) = d(c)` dają ideał wyznaczony przez wagi liczb pierwszych w rozkładach a, b i c.'));
  paragraph(two, t('For `3 + 13 = 16`, the local triple `(1, 7, 8)` gives W = 8. Global derivatives attain exactly `16ℤ`. Bounding the weights needed across infinite families remains open, as does effective abc.',
    'Dla `3 + 13 = 16` lokalna trójka `(1, 7, 8)` daje W = 8. Globalne pochodne osiągają dokładnie `16ℤ`. Otwarte pozostają ograniczenie potrzebnych wag dla nieskończonych rodzin oraz efektywna hipoteza abc.'));
  sources(two, [['papers/PAPER2_ABC_LOCAL_VS_PASTEN_WEDGE.md', t('Original paper', 'Oryginał artykułu'), 'EN · Markdown'], ['papers/paper2_local_lifts_vs_pasten_derivatives_lean4.tex', t('Manuscript', 'Rękopis'), 'EN · LaTeX'], ['lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean#L318', 'globalny_klin_leibniza_ideal_iff', 'Lean 4'], ['lean4/TorusPhysics/Branch2_CarryCollision/PastenLocalGlobalWedge.lean#L529', 'lokalny_vs_globalny_klin_separacja_3_13_16', 'Lean 4']]);
  const three = section(content, 'audit', audit);
  paragraph(three, t('The audit examined revision `e3ad3d6`, including 28 specification goals and 129 graph links. It compared each witness with the Lean declaration, its statement and its axioms. A checked declaration establishes the proposition in its type. Some links between subjects additionally rely on a choice of model or on a separate lemma.',
    'Audyt dotyczył rewizji `e3ad3d6`, obejmującej 28 celów specyfikacji i 129 przejść grafu. Każdego świadka porównano z deklaracją Lean, jej treścią i aksjomatami. Sprawdzona deklaracja uzasadnia tezę określoną przez jej typ. Niektóre przejścia między tematami wymagają ponadto wyboru modelu lub odrębnego lematu.'));
  paragraph(three, t('At E55 the audit found a numerical label inconsistent with the exact value `148176/25`. In the shadow calculation it exhibited a second spatial metric compatible with the same clock law. The predicted excess of about 4.63% over the Schwarzschild shadow assumes both exponential metric functions.',
    'Dla E55 audyt wykrył etykietę liczbową niezgodną z dokładną wartością `148176/25`. W rachunku cienia wskazał drugi przestrzenny składnik metryki zgodny z tym samym prawem zegara. Przewidywana nadwyżka około 4,63% względem cienia Schwarzschilda wymaga przyjęcia obu wykładniczych funkcji metryki.'));
  const auditDir = 'research/wave-2.0-audit/';
  sources(three, [[auditDir + 'AUDYT-TORUS-PHYSICS.md', t('Original audit', 'Oryginał audytu'), 'PL · Markdown'], [auditDir + 'CELE-I-LUKI.md', t('Goals and gaps', 'Cele i luki'), 'PL · Markdown'], [auditDir + 'KRAWEDZIE.md', t('Witness-by-witness review', 'Przegląd świadków przejść'), 'PL · Markdown'], [auditDir + 'FIZYKA-I-FALSYFIKACJA.md', t('Models and falsification', 'Modele i falsyfikacja'), 'PL · Markdown'], [auditDir + 'dowody/ODTWORZENIE.md', t('How to reproduce the audit', 'Odtworzenie audytu'), 'PL · Markdown']]);
  const four = section(content, 'qg', gravity);
  paragraph(four, t('The report follows three calculations to their observable consequences. A common action that would derive the metric, quantization and coupling to matter from Torus dynamics remains open.',
    'Raport śledzi trzy rachunki aż do ich obserwowalnych konsekwencji. Wyprowadzenie metryki, kwantowania i sprzężenia z materią ze wspólnego działania dla dynamiki torusa pozostaje otwarte.'));
  const results = el('ul');
  for (const result of [
    t('Two supported masses. Assuming a coherent diagonal interaction with phases from the clock law, the state is separable exactly when `exp(iΔ) = 1`. An explicit bound on the phase error gives a sufficient condition for entanglement. The result depends on the assumed interaction.',
      'Dwie podparte masy. Przy założeniu spójnego oddziaływania diagonalnego o fazach wyznaczonych z prawa zegara stan jest separowalny dokładnie wtedy, gdy `exp(iΔ) = 1`. Jawne ograniczenie błędu fazy daje warunek wystarczający do splątania. Wynik zależy od przyjętego oddziaływania.'),
    t('Tidal detector. For one canonically quantized tensor mode, two pulses a quarter period apart give normalized leading excitation and de-excitation weights `(0, 4)` in the vacuum. A classical process with the matched symmetrized covariance gives `(2, 2)`. These are ideal model readouts.',
      'Detektor pływowy. Dla jednego kanonicznie skwantowanego modu tensorowego dwa impulsy oddalone o ćwierć okresu dają w próżni znormalizowane wagi wzbudzenia i deekscytacji `(0, 4)` w najniższym rzędzie. Proces klasyczny o dopasowanej symetryzowanej kowariancji daje `(2, 2)`. Są to odczyty idealnego modelu.'),
    t('Radial boundary. Along an incoming null ray in the static exponential metric, the parallelly transported tidal component `R(e,k,e,k) = −M²E²/r⁴` diverges at finite affine parameter as `r → 0`. The Kretschmann scalar tends to zero there.',
      'Brzeg radialny. W statycznej metryce wykładniczej składowa pływowa `R(e,k,e,k) = −M²E²/r⁴` w równolegle transportowanej bazie rozbiega się wzdłuż przychodzącego promienia zerowego przy skończonym parametrze afinicznym, gdy `r → 0`. Skalar Kretschmanna dąży tam do zera.'),
  ]) results.append(rich('li', result));
  four.append(results);
  paragraph(four, t('For the supplement’s 12 thematic modules, the report records 104 theorem declarations and 87 definitions as export roots. The Rust kernel checked 44,373 declarations including their dependencies.',
    'Dla 12 modułów tematycznych suplementu raport wymienia 104 deklaracje twierdzeń i 87 definicji jako punkty początkowe eksportu. Jądro w języku Rust sprawdziło wraz z zależnościami 44 373 deklaracje.'));
  const qg = 'research/quantum-gravity/';
  const lean = 'lean4/TorusPhysics/QuantumGravity/';
  sources(four, [[qg + 'README.md', t('Original quantum gravity report', 'Oryginał raportu o kwantowej grawitacji'), 'PL · Markdown'], [qg + 'KRYTERIA.md', t('Research criteria', 'Kryteria badawcze'), 'PL · Markdown'], [qg + 'POMIARY.md', t('Measurements and predictions', 'Pomiary i przewidywania'), 'PL · Markdown'], [qg + 'OSOBLIWOSCI.md', t('Singularities, entropy and information', 'Osobliwości, entropia i informacja'), 'PL · Markdown'], [lean + 'SupportedMasses.lean#L36', 'supported_masses_entangle', 'Lean 4'], [lean + 'TidalDetector.lean#L44', 'two_pulse_transition_weights', 'Lean 4'], [lean + 'TidalCurvature.lean#L242', 'tidal_tendsto_atBot', 'Lean 4'], [qg + 'kontrola-modeli.log', t('Numerical model checks', 'Wyniki kontroli modeli'), 'EN · log'], [qg + 'nanoda-quantum-gravity.log', t('Independent kernel verification', 'Wynik niezależnej weryfikacji jądra'), 'EN · log']]);
}

async function render() {
  setNavigation();
  if (doc === 'protocol') renderProtocol();
  if (doc === 'research') renderResearch();
  if (doc === 'transitions' || doc === 'modules') {
    const status = el('p', t('Loading the proof graph…', 'Wczytywanie grafu dowodu…'));
    status.setAttribute('role', 'status');
    content.append(status);
    try {
      const response = await fetch('proof_graph_ssot.json');
      if (!response.ok) throw new Error(String(response.status));
      const graph = await response.json();
      if (doc === 'transitions') renderTransitions(graph);
      else renderModules(graph);
      status.remove();
    } catch {
      status.textContent = t('The graph could not be loaded. Open the original document below.', 'Nie udało się wczytać grafu. Poniżej można otworzyć oryginał.');
      sources(content, [[doc === 'modules' ? 'LEAN_MODULES.md' : 'TRANSITIONS.md', titles[doc], 'EN · Markdown']]);
    }
  }
  if (location.hash) document.getElementById(location.hash.slice(1))?.scrollIntoView();
}
render();
