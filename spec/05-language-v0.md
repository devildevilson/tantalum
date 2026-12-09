<!-- SPDX-FileCopyrightText: 2026 Tantalum Project Contributors -->
<!-- SPDX-License-Identifier: CC-BY-4.0 -->

# Спецификация v0: Язык программирования Tantalum (`ta`)

**Статус:** Draft v0 (актуальная ревизия, полностью соответствующая компилятору v0).  
**Лицензия текста спецификации:** `CC-BY-4.0`.  
**Смежные спецификации:** [01-artifact-format-v0.md](01-artifact-format-v0.md) (TAELF / `.taexp`), [04-object-and-linking-v0.md](04-object-and-linking-v0.md) (`.taobj` / `.talib` / `ta link`), [06-platform-evolution.md](06-platform-evolution.md) (оси эволюции, ABI, подписи, локаль-независимость).

---

## 1. Базовые принципы

1. **Жертвуем удобством языка ради оптимизации и инфраструктуры:**
   - Язык не вводит скрытых рантайм-механизмов (GC, неявных vtable, неявных аллокаций, неявных блокировок, глобальных локалей ОС, `init_array`, `dlopen`), даже если это требует от программиста более явных записей.
   - Места, где язык намеренно не закрывает инфраструктурную механику «магией» (например, переключение аллокатора, сервисов, будущего `runtime_context` или границ `unsafe`), оформляются через явные проверяемые контракты, которые напрямую стыкуются с линковщиком, загрузчиком и ABI.
2. **Строгий explicit для runtime, свободный implicit для compile-time:**
   - В runtime все преобразования типов явные: `if`/`while`/`for`-условие требует строго `bool`, числовые касты записываются явно (`i64(x)`, `f64(n)`), передача владения (`move x`) и копирование (`a : copy T`) явные, конструкторы классов явные (`x : T = {5}`, `T{5}`).
   - На этапе компиляции (вывод типов `a := 0`, адаптация нетипизированных литералов, constant folding, `const fn`, `if const`, `for const`, вывод параметров шаблонов) компилятор максимально снимает рутину без потерь производительности.
3. **Zero-cost abstractions и локаль-независимость:**
   - Динамическая диспетчеризация вынесена из `class` в явный `runtime I`; функции без захватов представлены 0-байтными функторами с прямым инлайнингом; итераторы работают на стеке без аллокаций.
   - Ни одна операция языка или стандартной библиотеки (форматирование, парсинг чисел, округление `f32`/`f64`) не обращается к глобальной локали ОС.
4. **Рекомендуемый стиль кода:** `snake_case` для идентификаторов, констант и типов; отступ **2 пробела**; для внутренних членов класса без ключевых слов приватности используется соглашение `_name` (для жёсткой изоляции — `runtime I`).

---

## 2. Лексика, UTF-8, ASI и литералы

- **Кодировка исходников:** строго валидный UTF-8 (проверяется лексером до парсинга).
- **Комментарии:** `// до конца строки` и `/* блочные */`.
- **Автоматическое завершение инструкций (ASI, правило Go):** `;` в конце строки не обязательна; лексер вставляет виртуальную `;` при переводе строки после токенов, завершающих выражение или инструкцию (`ident`, литералы, `true`, `false`, `null`, `return`, `break`, `continue`, `self`, `this`, `any`, `type`, `vatypes`, `default`, `delete`, `)`, `}`, `]`). Внутри одной строки `;` допустима.
- **Фигурные скобки:** `{}` в выражениях и типах обозначают кортежи/инициализаторы; самостоятельный блок области видимости записывается как **`do { ... }`**. Конструкции с заголовком (`fn`, `if`, `else`, `while`, `for`, `match`, `class`, `union`, `interface`, `impl`, `export`, `namespace`, `with`, `defer`, `errdefer`, `unsafe`, `test`) открываются напрямую с `{ ... }`.
- **Числовые литералы:** десятичные (`42`, `1_000_000`), шестнадцатеричные (`0xFF`, `0xDEAD_BEEF`), вещественные (`3.14`). Нетипизированный целый литерал по умолчанию имеет тип `i32`, вещественный — `f64`, но адаптируется к ожидаемому числовому типу на этапе компиляции (`x : u64 = 10`, `y : f32 = 1.5`).
- **Строковые и символьные литералы:**
  - `"abc"` → `view(u8)` (байты, полный набор экранирования `\n`, `\r`, `\t`, `\\`, `\"`, `\0`, `\xHH`, `\uXXXX`, `\UXXXXXXXX`; допускают переносы строк внутри кавычек).
  - `c8"..."` (синоним `c"..."`) → `view(c8)` (UTF-8), `c16"..."` → `view(c16)` (UTF-16), `c32"..."` → `view(c32)` (UTF-32).
  - `r"..."`, `rc8"..."`, `rc16"..."`, `rc32"..."` — сырые строки, экранирующие только `\"` и `\\`.
  - Символьные литералы (строго 1 символ): `'a'` (ASCII) → `u8`, `'ж'` (BMP) → `u16`, `'😀'` (> `0xFFFF`) → `u32`, а также явные `u8'...'`, `u16'...'`, `u32'...'`, `c8'...'`, `c16'...'`, `c32'...'`.
  - **Пользовательские префиксные литералы:** `fn operator <prefix>(s : view(u8)) : R` вызывается как `<prefix>"..."` или `<prefix>'...'` (встроенные префиксы `r`, `c*`, `rc*`, `u8`/`u16`/`u32` зарезервированы).

---

## 3. Модули, логические импорты, многофайловость и `export`

```ta
module core/geometry

import core/math::v1 as m          // бинарный контракт .taexp или экспорт-блок модуля
import acme/util::detail as util   // конкретный namespace исходного модуля
import core/constants              // алиас по умолчанию = последний сегмент (`constants`)

using coord = f64

namespace detail {
  pi : const f64 = 3.141592653589793
  lut : const array(u8, 4) = {1, 2, 4, 8}
}

static call_count : mut u64 = 0    // статическая переменная в .data/.bss

fn hypot_sq(x : coord, y : coord) : coord   // forward-декларация (реализация ниже или в другом .ta-файле)

export v1 {                        // abi(std) по умолчанию
  class point {                    // внутри export наследует abi(std)
    x : coord = 0.0
    y : coord = 0.0
  }

  fn dist_sq(p : point) : coord {
    call_count += 1
    return hypot_sq(p.x, p.y)
  }
}

fn hypot_sq(x : coord, y : coord) : coord {
  return x * x + y * y
}
```

- **Разрешение логических импортов:** `import <family>/<name>[::<ns_or_export>] [as <alias>]` ищет артефакты по корневым каталогам от сборщика в порядке **`--sys-root` → `--pkg-dir` / `-I`**:
  1. `<root>/<family>/<name>/<blk>.taexp` — бинарный интерфейс библиотеки (порождает `ObjImportReq` в `.taobj`, связывается через `ta link --provider-exp` / `--bind`).
  2. `<root>/<family>/<name>/*.ta` — многофайловый исходный модуль (файлы объединяются в отсортированном порядке с проверкой совпадения имени `module`).
  3. `<root>/<family>/<name>.ta` — однофайловый исходный модуль.
  *(Устаревшие формы `import lib::v1 as a` и `import mod foo as a` сохранены для обратной совместимости.)*
- **Многофайловые модули:** `ta compile a.ta b.ta -o out.taobj` и `ta test a.ta b.ta` объединяют несколько `.ta`-файлов одного модуля (с поддержкой взаимных forward-деклараций и `impl`).
- **Роль `export` и правила `abi(...)` по умолчанию:**
  - На границе **библиотека ↔ библиотека** `export` генерирует бинарный `.taexp`; на границе **код ↔ код** ведёт себя как `namespace`.
  - `export v1 { ... }` без `abi(...)` берёт `abi(std)`; `class`/`union` вне `export` берёт `abi(native)` (не может пересекать `export`-границу), а внутри `export` (или при реэкспорте `export v1 { detail::my_type }`) наследует `abi(...)` этого `export`-блока.
- **Модульные `const` и `static`:**
  - `name : const [T] = expr` — compile-time константа (скаляр или массив-таблица в `.rodata`, в т.ч. вычисляемый через `const fn`).
  - `static name : [mut] [T] = const_expr` — статическое хранилище в `.data`/`.bss` без `init_array` и без деструкторов; объявленная внутри функции `fn ping() { static hits : mut i32 = 0 }` доступна и локально (`hits`), и снаружи как **`ping::hits`**.

---

## 4. Система типов, переменные, кортежи и операторы

### 4.1. Встроенные и составные типы
- **Примитивы:** `void`, `bool`, `i8`, `i16`, `i32`, `i64`, `i128`, `u8`, `u16`, `u32`, `u64`, `u128`, `f32`, `f64`, `usize`, `isize`, `c8`, `c16`, `c32`, `pointer` (нулевой литерал `null`), `error` (`u32`, `0` = нет ошибки).
- **Числовые интерфейсы (встроенные):** `signed`, `unsigned`, `integral`, `float`, `number`.
- **Перечисления и флаги:**
  - `enum color : u8 { red = 1, green, blue }` (по умолчанию `i32`, номинальный тип, явные касты `i32(c)` / `color(x)`).
  - `enum flags perm : u32 { read, write, exec, rw = read | write }` — одиночные флаги имеют тип `perm`, комбинации `|` / `rw` — отдельный тип **`flags(perm)`** (`flags(perm){}`, `|`, `&`, `^`, `~`, `|=`, `&=`, `^=`, проверка вхождения `perm::write in mask`).
  - Встроены `ta::enum_name(val) : view(u8)` и `ta::enum_from_name(E, s) : variant(E, error)`.
- **Последовательности:** `array(T, N)` (фиксированный массив длины `N : const usize`), `view(T)` и `view(mut T)` (`{ ptr : pointer, len : usize }`).
- **Кортежи:** `{i32, f64}` и именованные типы кортежей `{x : i32, y : f64}` (структурно совместимы между собой); доступ по `t.x`, `t.0`, `t[0]` (compile-time индекс), `.len`, разворачивание (spread) `...tup` в вызовах и литералах `{0, ...pair, 9}` (вычисляется строго один раз). Однородный кортеж `{1, 2, 3}` поддерживает `.view()` и `.view_mut()`.
- **Ссылки, владение и полиморфизм:** `ref T`, `ref mut T` (синоним `mut ref T`), `variant(T0, T1, ...)`, `unique T`, `shared T`, `runtime I`, `runtime mut I`, `unique runtime I`, `shared runtime I`.
- **Низкоуровневые (`unsafe`) типы:** `union Name [abi(...)] { ... }` и тонкий 8-байтный указатель на функцию `fn_ptr(P...) : R`.

### 4.2. Объявления переменных, деструктуризация и операторы
```ta
a := 10                          // неизменяемая, i32
b : mut = 20                     // изменяемая, i32
c : mut i64 = 30                 // изменяемая, явный тип
r : ref = a                      // сокращённый вывод типа ссылки (ref i32)
rm : ref mut = b                 // или `rm : mut ref = b`

{x : mut, y : mut} := {1, 2}     // деструктуризация с индивидуальным mut
{x, y} = {y, x}                  // одновременное деструктурирующее присваивание (swap)

val := cond ? 10 : 20            // тернарный оператор (cond строго bool)
T := use_64 ? i64 : i32          // тернарный оператор в позиции типа (compile-time bool)
```

- **Составные присваивания:** `+=`, `-=`, `*=`, `/=`, `%=`, `|=`, `&=`, `^=`, `<<=`, `>>=`.
- **Перегрузка операторов в классах:** методы `operator+`, `-` (бинарный и унарный `fn operator-(this : self)`), `*`, `/`, `%`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `+=`, `-=`, `*=`, `/=`, `%=`, `|=`, `&=`, `^=`, `<<=`, `>>=`, `|`, `&`, `^`, `<<`, `>>`, `~`, а также `operator[]` (const и `this : mut self` перегрузки с произвольным ключом и возвратом `ref T` / `ref mut T`).
- **Индексация и границы:**
  - `{1, 2, 3}[3]`, `"abc"[5]`, `arr[5]` (при константном индексе) — **ошибка компиляции**.
  - `v[i]` в runtime — быстрый доступ с проверкой `i < v.len` (`runtime trap` при выходе, устраняется LLVM `-O2` в циклах `0..v.len`).
  - `v.get(i) : variant(ref T, void)` и `v.get_mut(i) : variant(ref mut T, void)` — безопасный доступ без trap, идеально сочетаемый с `or` (`v.get(5) or -1`).

---

## 5. Классы, наследование, интерфейсы, `impl` и жизненный цикл

```ta
interface scorable {
  bonus : i32 = 0
  fn score(this : self) : i32 {
    return this.bonus
  }
}

class entity : scorable {
  id : i32 = 1
  bonus : i32 = 0

  fn score(this : self) : i32 {
    return this.id * 10 + this.bonus
  }

  dtor { /* база разрушается после наследника */ }
}

class player : entity {          // одиночное наследование (Base по смещению 0)
  level : i32 = 1

  fn score(this : self) : i32    // forward-декларация метода, тело в impl ниже
}

impl player {
  fn score(this : self) : i32 {
    return this.id * 10 + this.level * 5 + this.bonus
  }
}
```

- **`interface`:** контракт полей и методов без скрытых vtable; поддерживает поля и методы со значениями/реализацией по умолчанию и наследование интерфейсов (`interface I2 : I1`).
- **Построение классов:**
  - `class C : I` — проверяет реализацию `I`; `class C from I` — разворачивает поля и методы по умолчанию из `I`.
  - **Одиночное наследование классов `class Derived : Base, I1, I2`:** подобъект `Base` размещается по смещению `0` (префиксная раскладка). `Derived` наследует поля (с дефолтами), методы (с поддержкой переопределения) и интерфейсы `Base`. Поддерживается бесплатный upcast `ref Derived -> ref Base` и `ref mut Derived -> ref mut Base` (без срезки объектов по значению) и коэрсия в `runtime I` унаследованных интерфейсов. Деструкторы вызываются в обратном порядке: `Derived::dtor` → поля `Derived` → `Base::dtor` → поля `Base`.
  - `impl C { ... }` (в т.ч. `impl alias::C { ... }` и шаблонный `impl my_box(T : type) { ... }`) добавляет или реализует методы класса.
- **Жизненный цикл (`ctor`, `dtor`, `copy`, `move`, `swap`):**
  - Инициализация класса всегда явная в `{}`: `p : player = {}`, `p : player = {1, 0, 5}`, `p : player = {id := 7, level := 3}`, `player{id := 7}` (неявное `p : player = 7` запрещено).
  - В теле `ctor(...)` поля с умолчаниями инициализируются сверху вниз заранее; первое присваивание `=` полю без умолчания инициализирует его; чтение неинициализированного поля или `this` до полной инициализации — ошибка компиляции.
  - Отказоустойчивый `ctor(...) : error` возвращает `variant(C, error)` и при отказе разрушает уже инициализированные поля в обратном порядке.
  - `dtor { ... }` (`drop_effect = none`) и `dtor : error { ... }` (`drop_effect = error`, транзитивен вверх по типам и требует `error`/`variant(..., error)` в возврате владеющей функции).
  - Спецметоды `ctor() = default|delete`, `dtor = default`, `copy(o)` / `copy = default|delete`, `move(o)` / `move = default|delete`, `swap(o)` / `swap = default|delete` + встроенный `swap(a, b)`.

---

## 6. Функции, функторы, лямбды, `pure` и `unsafe`

```ta
fn connect(host : view(u8), port : u16 = 8080, tls : bool = true) : i32 {
  return i32(port) + (tls ? 1 : 0)
}

pure fn square(x : i32) : i32 {
  return x * x
}

fn counter [mut n : i32 = 0] () : i32 {    // модульный stateful-функтор
  n += 1
  return n
}

fn ping() : i32 {
  static hits : mut i32 = 0                // доступен снаружи как `ping::hits`
  hits += 1
  return hits
}

union float_bits abi(std) {
  f : f32
  u : u32
}

unsafe fn to_bits(x : f32) : u32 {
  b := float_bits{f := x}
  return b.u
}
```

- **Значения по умолчанию и аргумент `default`:** хвостовые значения по умолчанию в функциях, методах и шаблонах проверяются в области модуля (без захвата локалов вызывающей стороны). На месте вызова можно явно запросить значение по умолчанию словом `default`: `connect("localhost", default, false)`.
- **Перегрузка функций:** по числу аргументов, типам и номинальным интерфейсам (`точный тип > дочерний интерфейс > базовый интерфейс > signed/unsigned/float > integral > number > fn > any > vaargs`); внутри одного `export`-блока имена функций уникальны.
- **Функции как 0-байтные функторы и лямбды:**
  - Каждая функция `fn f(...)` при передаче как значение имеет уникальный 0-байтный тип; передача в шаблонный параметр `cb : fn` или `cb : fn(i32) : i32` генерирует прямой вызов с полным инлайнингом.
  - Любой `class` с `operator()` (или `class C from fn(P...) : R`) является функтором.
  - Лямбды `fn [captures](params) : R { ... }` и `pure fn [captures](...) : R { ... }` поддерживают first-class захваты: `[x]`, `[mut x]`, `[move x]`, `[&x]`, `[n := expr]`, `[=]`, `[&]`; `runtime fn(P...) : R` / `unique|shared runtime fn(P...) : R` дают динамический полиморфизм коллбэков.
- **`pure fn`:** статически запрещает `mut`-параметры/ресивер, `view(mut T)`, `ref mut T`, `runtime mut I`, `pointer`, `mut static`, `unsafe`, аллокации и вызовы не-`pure` функций. Помечается `TA_FN_FLAG_PURE` в `.taexp` и атрибутами `memory(none|read) nosync nofree` в LLVM IR.
- **`unsafe`-мир (`unsafe fn`, `unsafe { ... }`, `union`, `fn_ptr`):**
  - Вне `unsafe` запрещены вызовы `unsafe fn`, чтение/запись полей `union` и косвенный вызов `fn_ptr`. Блок `unsafe` запрещён внутри `pure fn`.
  - `union` не допускает полей с деструкторами; все поля лежат по смещению `0`.
  - `fn_ptr(P...) : R` — тонкий 8-байтный указатель на свободную функцию (поддерживает `null`, `==`/`!=`, присваивание из имени функции; при оптимизации допускается схлопывание идентичных тел по модели ICF).

---

## 7. Владение, заимствование, borrow-checker, аллокатор и `runtime I`

- **Borrow-by-default и явный `copy`:**
  - Параметр `a : T` для классов передаётся неизменяемым заимствованием по указателю (`0` копий); `a : mut T` — изменяемым заимствованием; `a : copy T` (`TA_PASS_COPY`) — явной локальной копией; `a : move T` — с передачей владения.
- **Необнуляемые ссылки `ref T` / `ref mut T`:** 8 байт, без default-конструктора `{}`, без привязки к rvalue, с прозрачным auto-deref при чтении/доступе к полям/вызовах и безопасным сужением `ref mut T -> ref T`. Замена nullable-указателя `T*` — `variant(ref T, void)` / `variant(ref mut T, void)`.
- **Упрощённый borrow-checker (без аннотаций `'a`):**
  1. **Запрет побега (no dangling):** `ref`, `view`, `runtime I`, `[&x]`-лямбда и стековый итератор не могут пережить заимствованную локальную переменную (ни через `return`, ни через присваивание во внешнюю область).
  2. **Aliasing XOR Mutability + NLL:** запрещена мутация при активном заимствовании и чтение при активном `mut`-заимствовании; заимствование освобождается сразу после последнего использования (NLL).
  3. **Непересекающиеся поля структур:** `a.x` и `a.y` заимствуются независимо (`swap(a.x, a.y)` разрешён; `swap(a.x, a.x)` запрещён).
  4. **Защита от инвалидации итераторов:** `for x := container` закрепляет заимствование `container` на всё тело цикла.
- **`unique T` и `shared T`:**
  - `unique T` (16 байт `{ ptr, deleter }`, move-only) и `shared T` (8 байт, указатель на единый блок `[strong_count | deleter | T]`, только для `drop_effect == none`, явный `.clone()`).
  - Конструирование в куче всегда явное и проверяемое: `unique(T, init) : variant(unique T, error)` и `shared(T, init) : variant(shared T, error)`.
  - Базовый аллокатор — библиотечный сервис (`allocate`/`free`), подменяемый через `ta link --bind`; локальная подмена — `with allocator = my_arena { ... }`.
- **Явный полиморфизм `runtime I`:**
  - `runtime I` / `runtime mut I` (16 байт `{ data_ptr, witness }`), `unique runtime I` (16 байт `{ data_ptr, witness }`, делетер хранится в заголовке хипа перед объектом), `shared runtime I` (16 байт `{ blk_ptr, witness }`). В v0 компоненты, отдающие наружу `unique runtime I` или колбэки, живут до завершения процесса.
  - `WitnessTable(T, I)`: 32-байтный заголовок `{ size, align, shared_payload_off, flags, type_meta, methods_off }` + `field_offsets : [u64; F]` + `method_ptrs : [pointer; M]`. Экспортируемые интерфейсы входят в `IfaceDef[]` файла `.taexp` и `exec_api_hash`.

---

## 8. Обобщённое программирование и compile-time (`meta`, `const fn`, `ta::*`)

```ta
class ring(T : type, N : const usize = 16) {
  data : array(T, N)
  len  : usize = 0
}

fn copy_slice(dst : view(mut T : type), src : view(T)) : usize {
  n : mut usize = dst.len < src.len ? dst.len : src.len
  for i := 0..n {
    dst[i] = src[i]
  }
  return n
}

fn sum_all(xs : vaargs number) : i64 {
  acc : mut i64 = 0
  for const x := xs {
    acc += i64(x)
  }
  return acc
}

const fn choose_int(wide : bool) : type {
  if wide { return i64 }
  return i32
}
```

- **Единые шаблонные параметры `(...)` в произвольном порядке:** `a : any`, `a : I`, `T : type` (с опциональным умолчанием `T : type = i32`), `N : const T` (`N : const usize = 16`), `b : as a`, вариативные `Ts : vatypes` и `xs : vaargs T|any|I` (не более одного на сигнатуру; внутри функции доступен кортеж `args`), а также **вложенный вывод** `view(T : type)`, `view(mut T : type)`, `array(T : type, N : const usize)`, `my_box(T : type)`, `ref T : type`.
- **Compile-time ветвление и циклы:**
  - `if const <cond> { ... } else { ... }` (внутри функций и на верхнем уровне модуля; невыбранная ветка полностью отбрасывается).
  - `for const x := tup { ... }` (разворачивается при компиляции по элементам кортежа значений, кортежа типов, `args` или `(meta T).fields`).
- **Функции времени компиляции `const fn`:** всегда вычисляются при компиляции (не порождают runtime-символ), могут возвращать как значения, так и `type`.
- **Единая compile-time рефлексия `meta X`:**
  - `(meta T).name`, `.size`, `.align`, `.is_class`, `.is_tuple`, `.is_numeric`, `.is_enum`, `.is_flags`, `.is_copyable`, `.is_movable`, `.is_swappable`, `.needs_drop`, `.can_default_construct`, `.fields` (`f.name`, `f.type`, `f.offset`, `f.index`, `f.is_mut`, `f.has_default`, `f.get(obj)`, `f.set(obj, val)`), `.methods` (`m.name`, `m.ret_type`, `m.is_mut`, `m.params`), `.variants` (`v.name`, `v.value`, `v.is_composite`), а также `meta fn_name` и `meta ta::build`.
- **Встроенное пространство имён `ta::*`:**
  - Типы и память: `ta::sizeof`, `ta::alignof`, `ta::typeof`, `ta::tuple(obj|T)`, `ta::unsafe_view(T, ptr, len)`, `ta::unsafe_view_mut(T, ptr, len)`, `ta::construct(T, buf, init)`, `ta::destroy(T, buf)`, `ta::view_as(T, buf)`, `ta::view_as_mut(T, buf)`.
  - Перечисления и ошибки: `ta::enum_name`, `ta::enum_from_name`, `ta::error_str`, `ta::error_owner`.
  - Компилятор, сборка и линковщик: `ta::build` (TAVL-конфигурация из `--define-file` / `--define` с `ta::build.target`), `ta::compile_error`, `ta::static_assert`, `ta::file`, `ta::line`, `ta::fn_name`, `ta::module_name`, `ta::link_id("domain", "key") : u64`, `ta::link_count("domain") : u64`.

---

## 9. Ошибки (`error`, `or`, `defer`/`errdefer`), управление потоком и `ta test`

```ta
error io {
  eof,
  perm,
  busy
}

fn load_first(v : view(i32), log : mut i32) : variant(i32, error) {
  defer log += 1                   // выполнится при любом выходе
  errdefer log += 100              // выполнится только при возврате ошибки или dtor-ошибки
  val := v.get(0) or return io::eof
  return val
}
```

- **Ошибки `error`:** одиночная форма `error io_fail` и групповая `error io { eof, perm }`. Каждая ошибка интернируется загрузчиком `ta_lib_open` в `ta_error_registry_t` (`O(1)` хэш-таблица с квотой `max_errors_per_lib`) в RELRO-слот `.ta.error_slots`; диагностика доступна через `ta::error_str(e)` и `ta::error_owner(e)`.
- **Оператор `or`:** работает на `error`, `variant(T, error)` и `variant(T, void)` в трёх формах: `expr or fallback`, `expr or return [val]`, `expr or { ... }` (для `error`/`variant(T, error)` в ветке `or` доступна переменная `err : error`; при `or return` целевая переменная не инициализируется, а `defer`/`errdefer` и `dtor` предыдущих живых локалов отрабатывают в обратном порядке).
- **`defer` и `errdefer`:** LIFO-выполнение при выходе из области видимости (`return`, `break`, `continue`, `or return`); `return`/`break`/`continue` внутри `defer` запрещены. `errdefer` срабатывает при возврате ошибки или ошибке `dtor() : error` во вложенной области.
- **Управление потоком:**
  - `if cond { ... } else if cond2 { ... } else { ... }` (в т.ч. flow-sensitive `if v is T { ... } else { ... }`).
  - `match x { ... else { ... } }` — поддержан для `variant` (с narrowing и проверкой исчерпываемости), `enum` (с проверкой исчерпываемости), `error` и скалярных целых/символов/`bool`.
  - `while cond { ... }`.
  - `for i := start..end { ... }` (`[start, end)`) и `for i := start..=end { ... }` (`[start, end]`) — нетипизированный литерал начала перенимает целый тип правой границы.
  - `for x := container { ... }` / `for x : mut = container { ... }` — работает на `view`, `array`, однородных кортежах и любых классах со стековым протоколом итераторов (`iter`/`iter_mut` → `next(this : mut self) : variant(Elem, void)`).
  - C-style цикл `for init; cond; step { ... }` (`cond` строго `bool`; любая из трёх частей может быть опущена).
  - `break`, `continue`, `return [expr]`.
- **Встроенные тесты и оптимизация:**
  - `test "name" { assert(cond) }` — исключаются из обычных `.taobj`/`.talib`/`.tadyn` и запускаются командой `ta test [-O0|-O1|-O2|-O3|-Os|-Oz] <files.ta>...` (компиляция → `ta link` → `ta_lib_open` без `dlopen`).

---

## 10. Запланированные направления после v0

- **Система сборки (`build.tavl` / `ta build`)** и каноническая раскладка пакетов `.tapkg`.
- **Стандартная библиотека (`stdlib/`):** базовые аллокаторы, контейнеры (`vec`, `string`, `hash_map`), локаль-независимое форматирование/парсинг чисел, `print` и расширенный `assert(cond, fmt, ...)`.
- **Обобщённый `with` и `runtime_context`** (передача контекста, сервисов и безопасная замена `thread_local` поверх автономного загрузчика).
- **Compile-time теги (`tag` / атрибуты)** с опциональной эмиссией в `.ta.meta`.
- **Ревизия единообразия синтаксиса спецметодов** (`copy` / `move` / `swap`).
