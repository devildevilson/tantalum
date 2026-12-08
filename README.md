# Tantalum (`ta`)

**Tantalum (`ta`)** — язык программирования и языковая инфраструктура, в которой ABI, контракты модулей, доверие к бинарным артефактам, управление ресурсами и этап компиляции проектируются как единая система.

Принцип разработки: **сначала контракты и работающий прототип инфраструктуры (Этапы 0–1), затем компилятор языка поверх проверенных артефактов**.

## Статус

- **Этап 0 (в работе):** черновики нормативных спецификаций v0 для базового триплета `linux-x86_64-v1` — [spec/00-artifacts-v0.md](spec/00-artifacts-v0.md) (таксономия артефактов) и [spec/01-artifact-format-v0.md](spec/01-artifact-format-v0.md) (формат `TAELF`/`.tadyn` и `"TAEX"`).
- **Этап 1 (работающий прототип):**
  - библиотека форматов, диспетчер ошибок (`error_registry`) и доверенный загрузчик `ta_lib_read`/`ta_lib_open` без `dlopen` (`mmap` + RELRO `mprotect`, строгий `W^X`, подмена импортов, интернирование ошибок, `init`/`fini`) в `runtime/`;
  - CLI `ta` (`keygen`, `pack`, `sign`, `inspect`, `verify`) в `tools/`;
  - conformance-тесты формата и сквозной тест Этапа 1 на реальном PIC `.so` (подмена аллокатора с бюджетом, запрос 100 ГиБ → `error`, два изолированных экземпляра) в `conformance/`.

## Структура репозитория

- [`spec/`](spec/README.md) — нормативные спецификации форматов, ABI и языка (`CC-BY-4.0`).
- [`include/ta/`](include/ta/) — C-заголовки бинарных контрактов v0 (`Apache-2.0`).
- [`runtime/`](runtime/) — минимальная библиотека разбора/валидации форматов и ядро доверенного загрузчика `std::lib` (`MPL-2.0`).
- [`tools/`](tools/) — CLI-инструменты экосистемы (`GPL-3.0-or-later`).
- [`conformance/`](conformance/) — независимый набор тестов совместимости (`Apache-2.0`).
- [`LICENSES/`](LICENSES/) и [`LICENSE.md`](LICENSE.md) — тексты лицензий и карта лицензирования (REUSE/SPDX).

## Сборка и проверка

Требования (Linux x86-64): компилятор C11/C++20 (`gcc` или `clang`), `cmake` ≥ 3.20, `ninja` (или `make`), `libsodium`.

```bash
cmake -B build -G Ninja
cmake --build build
ctest --test-dir build --output-on-failure
```

Запуск CLI после сборки:

```bash
./build/tools/ta keygen  --pub pub.takey --sec sec.tasec
./build/tools/ta pack    --in raw.so --out lib.tadyn --id org.example.lib --embed-export --fn my_fn --sec sec.tasec
./build/tools/ta sign    --in lib.tadyn --out lib.signed.tadyn --sec sec.tasec
./build/tools/ta inspect <file.taexp | file.tadyn>
./build/tools/ta verify  <file.taexp | file.tadyn> [--key pub.takey | --pubkey <64-hex-chars>]
```

## Лицензия

Многоуровневая схема лицензирования (подробности и тексты в [LICENSE.md](LICENSE.md) и [REUSE.toml](REUSE.toml)):

- `GPL-3.0-or-later` — CLI-инструменты (`tools/`)
- `MPL-2.0` — runtime, стандартная библиотека и библиотека компилятора (`runtime/`)
- `CC-BY-4.0` — тексты спецификаций и документация (`spec/`)
- `Apache-2.0` — заголовки контрактов и conformance-тесты (`include/`, `conformance/`)
