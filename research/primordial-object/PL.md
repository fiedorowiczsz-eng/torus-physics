# Jeden obrót. Co z niego wynika?

Propozycja komunikacji naukowej i widoku atlasu. Nagłówek stawia pytanie, na które każdy kolejny artykuł może dać sprawdzalną odpowiedź.

## Czym jest obiekt pierwotny?

Projekt wychodzi od fazy okresowej. Dla ustalonego okresu $T>0$ i wybranego początku współrzędną rzeczywistą $x$ można jednoznacznie zapisać jako $x=nT+r$, gdzie $n$ jest całkowite i $0\le r<T$. Reszta opisuje położenie w cyklu, a $n$ mówi, do której kopii przedziału należy $x$. Sam odczyt fazy nie zachowuje licznika. Interpretacja $n$ jako liczby wykonanych obiegów wymaga historii ruchu i punktu startowego.

Drugim składnikiem jest reguła porównywania dwóch par współrzędnych. Nad ustalonym pierścieniem przemiennym $R$, w ustalonej bazie $R^2$, dwuliniowość, znikanie na równych argumentach i normalizacja na wektorach bazowych wyznaczają formę $\Omega(u,v)=u_1v_2-u_2v_1$. Nad liczbami rzeczywistymi oblicza ona pole równoległoboku ze znakiem. Jest to znana własność wyznacznika. Projekt daje sprawdzony dowód i stosuje tę samą formę w kilku konstrukcjach. Powiązanie rozkładu fazy z wprowadzeniem właśnie tej formy wymaga jawnej mapy. [Definicja](../../lean4/TorusPhysics/Spec.lean#L713) · [Twierdzenie o jednoznaczności](../../lean4/TorusPhysics/CompactionCore.lean#L37)

Jedna faza modulo okres tworzy okrąg. Para niezależnych współrzędnych fazowych z osobnymi identyfikacjami okresowymi ma przestrzeń stanów $S^1\times S^1$, czyli torus. Opis przez iloraz można podać wewnętrznie. Zanurzenie torusa w przestrzeni trójwymiarowej jest dodatkową konstrukcją. Określenie oscylatora fizycznego wymaga prawa ewolucji, wielkości mierzalnej i sposobu odczytu. Ta sama przestrzeń fazowa dopuszcza zarówno stan nieruchomy, jak i obroty o różnych prędkościach. Powstanie czasu fizycznego jest więc sensownym pytaniem badawczym. [Parametryzacja torusa](../../lean4/LekcjaModulo/ZanurzenieFraktal3D.lean#L40)

## Dwie drogi lektury

- **Matematyka.** Od definicji do niezmiennika, a następnie do konkretnej równoważności lub kontrprzykładu. Pierwszą opowieść można oprzeć na trójce $3+13=16$. W lokalnym podniesieniu da się osiągnąć klin 8, podczas gdy przy jednym globalnym prawie Leibniza każdy osiągalny klin jest podzielny przez 16 i wartość 16 jest osiągalna. Czytelnik widzi, co dokładnie zmienia dodatkowe założenie. [Artykuł o pochodnych arytmetycznych](../../papers/PAPER2_ABC_LOCAL_VS_PASTEN_WEDGE.md)
- **Fizyka.** Od wybranego modelu do odczytu przyrządu. Przykładem są dwa słabe impulsy detektora oddziałującego z jednym skwantowanym trybem fali grawitacyjnej. Przy wspólnej normalizacji wiodące wagi wzbudzenia i deekscytacji wynoszą 0 i 4. Dla określonej klasycznej fali o tej samej kowariancji symetrycznej wynoszą 2 i 2. Kwantowanie i sprzężenie detektora są tutaj danymi modelu. Następny artykuł mógłby zbadać, czy skalę fluktuacji i sprzężenie do materii można wyprowadzić z tego samego działania Torus. [Dowód dla detektora](../../lean4/TorusPhysics/QuantumGravity/TidalDetector.lean#L44)

Kierunek odwrotny jest szczególnie interesujący. Dla wybranej klasy struktur i mapy od obiektu do obserwacji trzeba określić, kiedy obserwacje wyznaczają obiekt z dokładnością do jawnej symetrii. Dobry test ujemny daje pojedyncza faza: ten sam odczyt odpowiada wszystkim $x+kT$. Dodatkowe dane potrzebne do rekonstrukcji stają się częścią twierdzenia. Taki program pozwala publikować konkretne wyniki, zanim rozstrzygnięte będzie pytanie o uniwersalność.

## Jak pokazać atlas

Proponuję zachować obecną mapę dowodów i przetestować drugie wejście z dwoma kierunkami lektury. W centrum znajduje się rozkład fazy, obok reguła Ω z odsyłaczem do jej założeń. Dwie widoczne strony to matematyka i fizyka. Obecne trzy konary pozostają dokładniejszym podziałem. Początkowa mapa przestrzenna pokazuje tylko wybrany obiekt i najbliższe powiązania. Ruch zatrzymuje się po wyborze lub na życzenie. Wyszukiwarka i widok płaski prowadzą do tych samych kart z trwałymi adresami.

Każda karta pokazuje tezę zwykłym językiem, dokładną deklarację Lean, założenia, źródła i interpretację. Strzałka zwrotna pojawia się przy dowodzie kierunku odwrotnego lub równoważności. Założenie modelu, wynik doświadczenia i skojarzenie tematyczne mają własne oznaczenia. Przed rozbudową poprośmy trzech czytelników o znalezienie jednego dowodu, jednej przesłanki fizycznej i jednego pytania otwartego. To pozwoli ocenić, czy wersja przestrzenna rzeczywiście pomaga.

## Kolejność promocji

Na stronie głównej proponuję pytanie „Jeden obrót. Co z niego wynika?”. Pierwsza publikacja może pokazać różnicę 8 i 16 z dowodem Lean. Druga może przedstawić algorytm jednoprzebiegowy dla wskazanej klasy rekurencji. Trzecia może pokazać odpowiedź detektora wraz z klasyczną kontrolą i zakresem modelu. Każdy materiał musi osobno podać wcześniejsze prace, wkład projektu i możliwość odtworzenia. Status wspólnego fundamentu pozostaje hipotezą przewodnią. [Artykuł o rekurencjach](../../papers/PAPER1_UNIMODULAR_SKOLEM.md) · [Raport o kwantowej grawitacji](../quantum-gravity/README.md)
