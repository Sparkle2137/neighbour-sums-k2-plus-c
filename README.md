# Neighbour sums of the form k² + c

> Not peer reviewed. We do not know whether the result is new. The proofs and Lean code were produced largely with Claude (Anthropic); I chose the problem and directed the work.

For a fixed integer `c`, can the numbers `1, 2, …, n` be put in a row so that every two neighbours add up to `k² + c` for some natural number `k`? (`k = 0` is allowed.)

This folder answers the question for every `c ≥ 1`, with proofs checked by Lean 4. The one part not in Lean is `c = 1`, `n ≤ 16`, a small computer search described below. The case `c = 0`, where neighbour sums are perfect squares, is Gerbicz's result (see [References](#references-and-method)).

## Results

All statements below are proved in Lean, with no `sorry` and no `native_decide`. The only axioms used are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

### c = 1 (`lean-c1/`)

**Theorem.** For every `n ≥ 20` there is such an ordering of `1, …, n`.
**Theorem.** For `n = 17, 18, 19` there is none.

```lean
theorem neighbour_sums_sq_add_one (n : Nat) (hn : 20 ≤ n) :
    ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ i (hi : i + 1 < l.length), ∃ k : Nat, l[i] + l[i+1] = k ^ 2 + 1

theorem no_ordering_17_18_19 (n : Nat) (h1 : 17 ≤ n) (h2 : n ≤ 19) :
    ¬ ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ i (hi : i + 1 < l.length), ∃ k : Nat, l[i] + l[i+1] = k ^ 2 + 1
```

The two theorems are in `K2/Main.lean` and `K2/Sharp.lean`. The case `n ≤ 16` is not in Lean. An exhaustive computer search gives: for `2 ≤ n ≤ 16` an ordering exists only for `n = 16`, for example `5, 12, 14, 3, 7, 10, 16, 1, 9, 8, 2, 15, 11, 6, 4, 13`.

### c = 2, …, 7 (`lean-c2plus/`)

**Theorem.** Let `n ≥ 2`. An ordering exists if and only if:

| c | Lean name | condition |
|---|---|---|
| 2 | `neighbour_sums_sq_add_two` | `n = 2`, `15 ≤ n ≤ 18` or `n ≥ 21` |
| 3 | `neighbour_sums_sq_add_three` | `n ≤ 5`, `11 ≤ n ≤ 13`, `16 ≤ n ≤ 18` or `n ≥ 20` |
| 4 | `neighbour_sums_sq_add_four` | `3 ≤ n ≤ 4`, `7 ≤ n ≤ 9`, `12 ≤ n ≤ 13` or `n ≥ 15` |
| 5 | `neighbour_sums_sq_add_five` | `4 ≤ n ≤ 6`, `8 ≤ n ≤ 9`, `11 ≤ n ≤ 14` or `n ≥ 16` |
| 6 | `neighbour_sums_sq_add_six` | `5 ≤ n ≤ 10` or `n ≥ 12` |
| 7 | `neighbour_sums_sq_add_seven` | `6 ≤ n ≤ 10` or `n ≥ 12` |

All six are in `K2C/SmallMain.lean`. For example:

```lean
theorem neighbour_sums_sq_add_three (n : Nat) (hn : 2 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ i (hi : i + 1 < l.length), ∃ k : Nat, l[i] + l[i+1] = k ^ 2 + 3) ↔
    n ≤ 5 ∨ (11 ≤ n ∧ n ≤ 13) ∨ (16 ≤ n ∧ n ≤ 18) ∨ 20 ≤ n
```

### c ≥ 8 (`lean-c2plus/`)

**Theorem.** Let `c ≥ 8` and `n ≥ 2`. An ordering exists if and only if `n ≥ c − 1`.

```lean
theorem neighbour_sums_sq_add (c n : Nat) (hc : 8 ≤ c) (hn : 2 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ i (hi : i + 1 < l.length), ∃ k : Nat, l[i] + l[i+1] = k ^ 2 + c) ↔ c - 1 ≤ n
```

This is in `K2C/Main.lean`. The "only if" direction is easy: the neighbour of `1` must be at least `c − 1`.

The statements use only Lean's core library. None of them mentions anything defined in the projects. `List.range' 1 n` is the list `[1, 2, …, n]`.

## Hand proofs and Lean proofs

| Part | Lean proof | Hand proof in this folder |
|---|---|---|
| `c = 1`, `n ≥ 20` | `lean-c1/` | `proofs/proof-c1.pdf`. The Lean proof follows it. |
| `c = 1`, `n = 17, 18, 19` | `lean-c1/K2/Sharp.lean`, a complete search run by the Lean kernel | None. The PDF states this only as a computer search. |
| `c ≥ 8` | `lean-c2plus/` | `proofs/proof-c-ge-8.pdf`. The Lean proof follows it and uses its tables. |
| `c = 2, …, 7` | `lean-c2plus/` | None. The Lean proof is the only proof here. |

Both PDFs are written in Turkish, with the theorems stated in English. Two things in them need a note:

- They refer to data files and a script `check.py`. Those files are not included here. The Lean projects contain their own copy of the data they need, and the Lean kernel checks it.
- They were written before the Lean work was finished. `proof-c-ge-8.pdf` says that it has not been translated into Lean; it has been since then (`lean-c2plus/`).

The Lean proof for `c = 2, …, 7` does not follow a hand proof. For large `n` it reuses the induction of the `c ≥ 8` proof, with one extra step and 108 new joining patterns (`GO.lean`, `JoinsGO.lean`). For `n ≤ 455` it uses explicit orderings (`SmallData2–7.lean`). The 42 small cases with no ordering are settled by a complete search run in the Lean kernel; the search is proved to miss nothing (`SmallSearch.lean`, `SmallImp.lean`).

## Building

Both projects need only Lean 4.20.0, with no Mathlib. If Lean is not installed:

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
```

Then, in a new terminal:

```bash
cd lean-c1
LEAN_NUM_THREADS=2 lake build

cd ../lean-c2plus
LEAN_NUM_THREADS=2 lake build
```

`elan` downloads the Lean version named in `lean-toolchain`. Each build ends with the `#print axioms` lines of its main theorems and `Build completed successfully`.

On a 2-core machine with `LEAN_NUM_THREADS=2`, the build from this folder took about 7 minutes for `lean-c1` and about 30 minutes for `lean-c2plus`.

`LEAN_NUM_THREADS` limits how many files are checked at once. A large data file can use about 1.5 GB of memory, so use 1 or 2 threads on a machine with little memory.

Output of the last build from this folder:

```
'neighbour_sums_sq_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'no_ordering_17_18_19' depends on axioms: [propext, Classical.choice, Quot.sound]
'neighbour_sums_sq_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'neighbour_sums_sq_add_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'neighbour_sums_sq_add_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'neighbour_sums_sq_add_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'neighbour_sums_sq_add_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'neighbour_sums_sq_add_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
'neighbour_sums_sq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## What the proofs rely on

- **Data checked by the kernel.** Much of each proof is explicit data: joining patterns, starting orderings and search certificates. The Lean kernel checks all of it with `decide +kernel`, through checkers whose correctness is proved in Lean.
- **Generators.** The Python scripts `gen_*.py` only translate data into Lean files, and the proofs do not depend on them being correct. `lean-c2plus/gen_small.py` reads `data/c2-7-orderings.txt`, and `gen_base.py` reads `data/exceptions.txt`. The other generators read the raw certificate files of the hand-proof packages, which are not included here. The generated Lean files are included, so the generators are not needed for building.

## References and method

The blow-up method is not new. The proofs here use induction by blowing up an ordering by a fixed factor and joining the pieces with a finite table. That idea comes from Gerbicz's proof for `c = 0`, and a fixed-factor blow-up with a finite joining table also appears in Jandhyala's work. According to `proofs/proof-c-ge-8.pdf`, that work also notes that the same route could be tried for other sets of sums.

- R. Gerbicz, note in OEIS [A090461](https://oeis.org/A090461) (21 January 2018): every `n ≥ 25` has an ordering whose neighbour sums are all perfect squares (the case `c = 0`).
- V. Jandhyala, *Triangular and pentagonal chains*, Zenodo, November 2026, not peer reviewed. [doi:10.5281/zenodo.24397795](https://doi.org/10.5281/zenodo.24397795).

`proofs/proof-c1.pdf` states that its details were worked out without consulting the text of Gerbicz's proof. According to `proofs/proof-c-ge-8.pdf`, its additions for `c ≥ 8` are these:

- `c` shrinks together with `n`.
- Four compatible paths let an interval grow at both ends at once.
- A core around zero is removed.
- An extension lemma covers the strip where `n` is close to `c`.

According to `proofs/proof-c1.pdf` (section 7), the parity rule described in the abstract of Jandhyala's work cannot be used for `c = 1`; the proof uses a sign condition instead.

## Layout

```
README.md, LICENSE, .gitignore
proofs/proof-c1.pdf          hand proof, c = 1, n ≥ 20 (Turkish)
proofs/proof-c-ge-8.pdf      hand proof, c ≥ 8 (Turkish)
lean-c1/                     Lean project for c = 1   (library K2)
lean-c2plus/                 Lean project for c ≥ 2   (library K2C)
lean-c2plus/data/            inputs of two generators
```

## License

Apache License 2.0, see `LICENSE`.
