# Tantalum (`ta`)

**Tantalum (`ta`)** — язык программирования и языковая инфраструктура, в которой ABI, контракты модулей, доверие к бинарным артефактам, управление ресурсами и этап компиляции проектируются как единая система.

Принцип разработки: **сначала контракты и работающий прототип инфраструктуры (Этапы 0–1), затем компилятор языка поверх проверенных артефактов**.

## Статус

- **Этап 0 (в работе):** черновики нормативных спецификаций v0 для базового триплета `linux-x86_64-v1` — [spec/00-artifacts-v0.md](spec/00-artifacts-v0.md), [spec/01-artifact-format-v0.md](spec/01-artifact-format-v0.md), [spec/03-trust-and-package-v0.md](spec/03-trust-and-package-v0.md), [spec/04-object-and-linking-v0.md](spec/04-object-and-linking-v0.md), [spec/05-language-v0.md](spec/05-language-v0.md).
- **Этап 1 (завершён):** кодек форматов `TAEX`/`TAMN`/`TABD`/`TAIM`/`TAER`/`TASG`, диспетчер ошибок (`error_registry`), доверенный загрузчик `ta_lib_read`/`ta_lib_open` без `dlopen` (`mmap` + RELRO `mprotect`, строгий `W^X`), CLI `ta keygen`/`pack`/`sign`/`inspect`/`verify`, сквозной тест с подменой аллокатора и двумя экземплярами.
- **Этап 2 (завершён):**
  - офлайн-хранилище доверия `.tatrust` (многоуровневое сужающееся делегирование + отзывы `key_id`/`payload_hash`) и пакет разработки `.tapkg` (канонический `tar+zstd`, `cfg/` в формате TAVL);
  - стык `Компилятор → Линковщик`: `.taobj` (`"TAOB"`), «умная» статика `.talib` (изоляция внутренних символов + подпись), прототип линковщика `ta link` (транзитивная статическая подмена сервисов для подзависимостей и плотные домены link-time ID `0..N-1`).
- **Этап 3 (первый рабочий компилятор v0):**
  - библиотека компилятора `compiler/` (`MPL-2.0`) на **LLVM C API**: лексер с ASI (без обязательной `;`), парсер, семантика (вывод типов `:=`/`: mut =`, строгий explicit runtime, constant folding, `interface`, `class C from I`, `impl C`, `for`/`while`/`if`/`do`, мономорфизация `number` + `as`), прямая генерация PIC `TAELF` `.taobj`;
  - команды `ta compile` и `ta test` (запуск встроенных `test "..." { ... }` через `ta link` + `ta_lib_open` без `dlopen`).

## Структура репозитория

- [`spec/`](spec/README.md) — нормативные спецификации форматов, ABI и языка (`CC-BY-4.0`).
- [`include/ta/`](include/ta/) — C-заголовки бинарных контрактов v0 (`Apache-2.0`).
- [`runtime/`](runtime/) — минимальная библиотека разбора/валидации форматов и ядро доверенного загрузчика `std::lib` (`MPL-2.0`).
- [`compiler/`](compiler/) — библиотека компилятора v0 на LLVM C API (`MPL-2.0`).
- [`tools/`](tools/) — CLI-инструменты экосистемы (`GPL-3.0-or-later`).
- [`conformance/`](conformance/) — независимый набор тестов совместимости (`Apache-2.0`).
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
./build/tools/ta compile     app.ta -o app.taobj [--emit-llvm]
./build/tools/ta test        app.ta
./build/tools/ta keygen      --pub pub.takey --sec sec.tasec
./build/tools/ta trust-grant --issuer-sec root.tasec --grant pub.takey:prefix:org.example.:publisher --out org.tatrust
./build/tools/ta obj-pack    --in mod.o --out mod.taobj --module mod ...
./build/tools/ta lib-pack    --in mod.taobj --out lib.talib --id org.example.lib --sec sec.tasec
./build/tools/ta link        --in app.taobj --in lib.talib --out app.tadyn --id org.example.app --root root.takey --trust org.tatrust ...
./build/tools/ta pkg-pack    --family example --name app --version 0.1.0 --dir stage/ --out example--app@0.1.0.tapkg --sec sec.tasec
./build/tools/ta inspect     <file.taexp | file.taobj | file.talib | file.tadyn | file.tatrust | file.tapkg>
./build/tools/ta verify      <file> [--key pub.takey | --root root.takey --trust org.tatrust]
```

## Лицензия

Многоуровневая схема лицензирования (подробности и тексты в [LICENSE.md](LICENSE.md) и [REUSE.toml](REUSE.toml)):

- `GPL-3.0-or-later` — CLI-инструменты (`tools/`)
- `MPL-2.0` — runtime, стандартная библиотека и библиотека компилятора (`runtime/`)
- `CC-BY-4.0` — тексты спецификаций и документация (`spec/`)
- `Apache-2.0` — заголовки контрактов и conformance-тесты (`include/`, `conformance/`)
