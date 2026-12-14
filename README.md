# Tantalum (`ta`)

**Tantalum (`ta`)** — системный и инфраструктурный язык программирования, в котором ABI, бинарные контракты модулей, доверие к артефактам, управление ресурсами и этап компиляции проектируются как единая система.

Принцип языка: **строгий explicit в runtime, свободный implicit в compile-time**, zero-cost абстракции и приоритет оптимизируемости и предсказуемой инфраструктуры.

## Статус (v0)

- **Спецификации v0 (`linux-x86_64-v1`):** [spec/00-artifacts-v0.md](spec/00-artifacts-v0.md), [spec/01-artifact-format-v0.md](spec/01-artifact-format-v0.md), [spec/03-trust-and-package-v0.md](spec/03-trust-and-package-v0.md), [spec/04-object-and-linking-v0.md](spec/04-object-and-linking-v0.md), [spec/05-language-v0.md](spec/05-language-v0.md).
- **Инфраструктура артефактов и безопасности (Этапы 1–2):**
  - бинарные контейнеры `TAELF` (`.taobj`, `.talib`, `.tadyn`), контракты `.taexp`, офлайн-доверие `.tatrust` (сужающееся делегирование + отзывы `key_id`/`payload_hash`), пакеты `.tapkg` (`tar+zstd`, конфиги TAVL);
  - доверенный загрузчик `ta_lib_read`/`ta_lib_open` без `dlopen` (`mmap`, строгий `W^X`, RELRO `mprotect`, потокобезопасный `ta_error_registry_t`, валидация всех релокаций, секций и подписей Ed25519);
  - линковщик `ta link` со статической транзитивной подменой сервисов, изоляцией символов `.talib` и плотными доменами link-time ID (`ta::link_id`).
- **Компилятор v0 на LLVM C API (`compiler/`, Этапы 3–7Г-2 + проходы аудита А–В):**
  - лексер с ASI, парсер, модульный семантический анализатор (`sema*.cpp`) и модульный LLVM-кодогенератор (`codegen*.cpp`);
  - типы и обобщения: `i8..i128`/`u8..u128`/`c8..c32`/`f32`/`f64`/`bool`/`void`/`pointer`/`error`, `view(T)`, `array(T, N)`, `variant(...)`, `flags(E)`, `enum`, `union`, `fn_ptr`, кортежи (включая именованные), шаблоны с выводом (`any`, `type`, `const`, `vaargs`, `vatypes`, `...spread`, `default`), перегрузка функций и операторов;
  - владение, память и безопасность: `unique`/`shared`, `with allocator`, 16-байтный `runtime I` / `unique runtime I`, единый LIFO-стек `defer`/`errdefer`/`dtor() : error`, `ref`/`ref mut` + облегчённый borrow-checker, транзитивный `pure fn`, явный `unsafe`-мир, наследование классов, `static`, `const fn` и compile-time рефлексия `meta T` + `ta::build` (TAVL);
  - ABI и кодогенерация: двунаправленный SysV AMD64 C ABI (`abi(C)`), `abi(std)`, проверяемая целочисленная арифметика CT == RT (wrap `+`/`-`/`*`, trap на `/0`, `INT_MIN/-1`, shift `>= width`, OOB `view`), freestanding 128-битное деление и встроенные `memset`/`memcpy`/`memmove` без зависимости от `libc`.
- **Верификация:** 25 наборов тестов в `conformance/` (включая безопасность загрузчика, двунаправленный C ↔ Tantalum `abi(C)` на `-O0`/`-O2`, runtime traps, сверку CT == RT, негативные тесты анализа владения и заимствований и эталонные распечатки MIR).

## Структура репозитория

- [`spec/`](spec/README.md) — нормативные спецификации форматов, ABI и языка (`CC-BY-4.0`).
- [`include/ta/`](include/ta/) — C-заголовки бинарных контрактов v0 (`Apache-2.0`).
- [`runtime/`](runtime/) — разбор/валидация форматов, криптография Ed25519/SHA-256 и доверенный загрузчик (`MPL-2.0`).
- [`compiler/`](compiler/) — модульная библиотека компилятора v0 на LLVM C API (`MPL-2.0`).
- [`tools/`](tools/) — CLI-инструменты `ta` (`GPL-3.0-or-later`).
- [`conformance/`](conformance/) — независимый набор conformance-тестов и фикстур (`Apache-2.0`).
- [`LICENSES/`](LICENSES/) и [`LICENSE.md`](LICENSE.md) — тексты лицензий и карта лицензирования (REUSE/SPDX).

## Сборка и проверка

Требования (Linux x86-64): компилятор C11/C++20 (`gcc` или `clang`), `cmake` ≥ 3.20, `ninja` (или `make`), `binutils` (`ld`, `objcopy`), `libsodium`, `libzstd`, `llvm` (`llvm-config` + `libLLVM`).

```bash
cmake -B build -G Ninja
cmake --build build
ctest --test-dir build --output-on-failure
```

### Форматированный вывод

В [примере print](examples/print/main.ta) вызов `fmt::print("Hello, {}!", "world")` печатает приветствие, а `fmt::println()` переводит строку. Для вывода с переводом строки за один вызов подходит `fmt::println("mask = {:#06x}, value = {:.2f}", 255, 3.14159) or return`. Компилятор проверяет формат и аргументы. Ошибки записи возвращаются в программу.

`std/fmt` содержит шаблоны, поэтому пример подключает его исходники через `-I stdlib`. При линковке нужны объекты `std/fmt` и `std/io`.

```bash
ta=./build/tools/ta
mkdir -p build/print
$ta compile stdlib/std/io/io.ta -o build/print/io.taobj
$ta compile stdlib/std/fmt/fmt.ta -I stdlib -o build/print/fmt.taobj
$ta compile --exe examples/print/main.ta -I stdlib -o build/print/main.taobj
$ta link --exe --in build/print/main.taobj --in build/print/fmt.taobj --in build/print/io.taobj --out build/print/demo
./build/print/demo
```

```text
Hello, world!
mask = 0x00ff, value = 3.14
```

### Экспериментальный C-bootstrap для стартовых `.tadyn`

Для этой цели нужны статическая glibc и архив libsodium под целевую платформу. Путь к архиву задаётся при конфигурации. Без него остаются доступны обычная сборка и API контекста.

```bash
cmake -B build -DTA_SODIUM_STATIC=/path/to/libsodium.a
cmake --build build --target boot_metadata
ctest --test-dir build -R 'conformance_(boot|hello_world)' --output-on-failure
```

Цель `ta_boot` собирает `build/lib/tantalum/linux-x86_64-v1/libta_boot.a`. При указанном `TA_SODIUM_STATIC` сборка `ta` включает и этот архив.

### Hello, world с динамической std/io

У [hello_world](examples/hello_world/build.cfg) один исходник. Профили `debug` и `release` связывают `std/io` статически. Профиль `dynamic` собирает подписанную `io.tadyn`. Из корня репозитория выполните

```bash
./build/tools/ta build --file examples/hello_world/build.cfg -p dynamic --out build/hello_world
./build/tools/ta inspect build/hello_world/dynamic/bin/linux-x86_64-v1/hello_world
./build/hello_world/dynamic/bin/linux-x86_64-v1/hello_world
```

Программа печатает `Hello, world!` и возвращает `0`. Переносите весь каталог `dynamic/` вместе с `std/lib/linux-x86_64-v1/io.tadyn`. Bootstrap отсчитывает путь от исполняемого файла. Если библиотека отсутствует или не прошла проверку, запуск завершается с кодом `125` до вызова `main`.

Для демонстрации `sign = { ephemeral = true }` создаёт временную пару ключей на каждую сборку. Открытый ключ встраивается в программу. Секретный ключ удаляется с временным каталогом. Программу и библиотеку из разных сборок следует хранить раздельно. Для постоянных ключей см. [настройки профиля](tools/spec/ta-build-v0.md#3-профили-программа-и-параметры).

В [тесте с общей зависимостью](conformance/test_boot_dynamic.cmake) обе ветки графа импортируют один счётчик. Команда `build/conformance/boot_dynamic/app` возвращает `12` после двух вызовов, вернувших `1` и `2`.

### Динамический импорт из одной библиотеки в другую

Если `left.ta` содержит `import counter::v1 as c`, компилятору нужен контракт `counter.taexp`, а линковщику — образ с этим встроенным контрактом.

```bash
./build/tools/ta compile left.ta -o left.taobj --emit-exp v1=left.taexp \
    --import-exp counter::v1=counter.taexp
./build/tools/ta link --in left.taobj --export-exp left.taexp --id org.ta.left \
    --provider-dyn dep=counter.tadyn:v1 --bind left:c=dep \
    --root publisher.takey --sec publisher.tasec --out left.tadyn
```

Здесь `dep` — имя ребра в графе [контекста](spec/02-loader-and-runtime-v0.md). Если оно совпадает с псевдонимом в исходнике, достаточно `--provider-dyn c=counter.tadyn`. По умолчанию используется блок `v1` и закрепляется хеш содержимого. Опция `--dyn-policy dep=publisher` разрешает совместимые обновления с тем же `library_id` и доверенной подписью издателя. При линковке `--root` включает проверку подписей входных библиотек, а `--sec` подписывает результат. При запуске C-bootstrap заново проверяет подписи всех библиотек.

### Команды

Основные команды CLI после сборки:

```bash
./build/tools/ta compile     app.ta -o app.taobj [-O0|-O2] [-I <dir>] [--emit-exp v1=app.taexp] [--emit-llvm] [--emit-mir] [--backend=ast|mir|auto] [--emit-selection <file>] [--emit-mod mod.tamod [--mod-repr A|B]] [--import-mod <mod>=<file.ta|file.tamod>]
./build/tools/ta compile     mod.tamod -o mod.taobj [--for app.taobj]...
./build/tools/ta test        app.ta [-O0|-O2] [-I <dir>] [--define key=val]
./build/tools/ta keygen      --pub pub.takey --sec sec.tasec [--force]
./build/tools/ta trust-grant --issuer-sec root.tasec --grant pub.takey:prefix:org.example.:publisher --out org.tatrust
./build/tools/ta obj-pack    --in mod.o --out mod.taobj --module mod ...
./build/tools/ta lib-pack    --in mod.taobj --out lib.talib --id org.example.lib --sec sec.tasec
./build/tools/ta link        --in app.taobj --in lib.talib --out app.tadyn --id org.example.app --root root.takey --trust org.tatrust ...
./build/tools/ta pkg-pack    --family example --name app --version 0.1.0 --dir stage/ --out example--app@0.1.0.tapkg --sec sec.tasec
./build/tools/ta inspect     <taexe | file.taexp | file.taobj | file.talib | file.tadyn | file.tatrust | file.tapkg>
./build/tools/ta verify      <file> [--key pub.takey | --root root.takey --trust org.tatrust] [--now <unix>] [--role publisher|builder]
```

### Экспериментальный HIR

`ta compile --emit-mod` по умолчанию пишет представление Б (`--mod-repr B`, ревизия 2). Для сравнения доступно `--mod-repr A` (ревизия 3). Старые файлы нужно пересобрать. Компилятор проверяет хеши контрактов для цели, с которой подготовлен модуль. Тела функций из Б при импорте читаются по запросу.

Для [примера со счётчиком](spec/08-tamod-v0.md#4-пример-со-счётчиком) без бинарной привязки достаточно следующих команд из корня репозитория.

```bash
ta=./build/tools/ta
src=conformance/fixtures/tamod
"$ta" compile "$src/counter.ta" --emit-mod counter.tamod -o counter.taobj
"$ta" compile --exe "$src/main.ta" --import-mod demo/counter=counter.tamod -o main.taobj
"$ta" compile counter.tamod --for main.taobj -o unit.taobj
"$ta" link --exe --in main.taobj --in unit.taobj --out app
```

Код возврата `app` равен `123`. При выборе бинарного блока передайте один и тот же `--import-exp demo/counter::v1=counter.taexp` при компиляции клиента и при сборке вспомогательного объекта с `--for`. Привязки для линковщика можно получить через `--emit-import-map` для каждого объекта.

## Лицензия

Многоуровневая схема лицензирования (подробности в [LICENSE.md](LICENSE.md) и [REUSE.toml](REUSE.toml)):

- `GPL-3.0-or-later` — CLI-инструменты (`tools/`)
- `MPL-2.0` — runtime, библиотека компилятора и стандартная библиотека (`runtime/`, `compiler/`, `stdlib/`)
- `CC-BY-4.0` — тексты спецификаций и документация (`spec/`, `README.md`)
- `Apache-2.0` — заголовки контрактов, сборочные скрипты и conformance-тесты (`include/`, `conformance/`, `CMakeLists.txt`)
