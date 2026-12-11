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

Основные команды CLI после сборки:

```bash
./build/tools/ta compile     app.ta -o app.taobj [-O0|-O2] [-I <dir>] [--emit-exp v1=app.taexp] [--emit-llvm] [--emit-mir] [--backend=ast|mir|auto]
./build/tools/ta test        app.ta [-O0|-O2] [-I <dir>] [--define key=val]
./build/tools/ta keygen      --pub pub.takey --sec sec.tasec [--force]
./build/tools/ta trust-grant --issuer-sec root.tasec --grant pub.takey:prefix:org.example.:publisher --out org.tatrust
./build/tools/ta obj-pack    --in mod.o --out mod.taobj --module mod ...
./build/tools/ta lib-pack    --in mod.taobj --out lib.talib --id org.example.lib --sec sec.tasec
./build/tools/ta link        --in app.taobj --in lib.talib --out app.tadyn --id org.example.app --root root.takey --trust org.tatrust ...
./build/tools/ta pkg-pack    --family example --name app --version 0.1.0 --dir stage/ --out example--app@0.1.0.tapkg --sec sec.tasec
./build/tools/ta inspect     <file.taexp | file.taobj | file.talib | file.tadyn | file.tatrust | file.tapkg>
./build/tools/ta verify      <file> [--key pub.takey | --root root.takey --trust org.tatrust] [--now <unix>] [--role publisher|builder]
```

## Лицензия

Многоуровневая схема лицензирования (подробности в [LICENSE.md](LICENSE.md) и [REUSE.toml](REUSE.toml)):

- `GPL-3.0-or-later` — CLI-инструменты (`tools/`)
- `MPL-2.0` — runtime, библиотека компилятора и стандартная библиотека (`runtime/`, `compiler/`, `stdlib/`)
- `CC-BY-4.0` — тексты спецификаций и документация (`spec/`, `README.md`)
- `Apache-2.0` — заголовки контрактов, сборочные скрипты и conformance-тесты (`include/`, `conformance/`, `CMakeLists.txt`)
