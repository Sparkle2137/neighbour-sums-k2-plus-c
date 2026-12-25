import K2.Joins
import K2.Base
import K2.Small
import K2.Sharp
/-
  Part 3: the main theorem.
-/
namespace K2

theorem okNb_spec : ∀ l : List Nat, okNb l = true →
    ∀ i (hi : i + 1 < l.length), ∃ k, l[i] + l[i+1] = k ^ 2 + 1
  | [], _, i, hi => by simp at hi
  | [a], _, i, hi => by simp at hi
  | a :: b :: l, h, i, hi => by
    simp only [okNb, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using isSq1_spec h.1
    | succ i => simpa using okNb_spec (b :: l) h.2 i (by simpa using hi)

/-- `H n` for every `n ≥ 41`, by strong induction. -/
theorem all_H (n : Nat) (hn : 41 ≤ n) : H n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 2008
    · exact base n hn h
    · have := step rows_ok (s := n % 49) (by omega) (ih (n / 49) (by omega) (by omega))
      rwa [show 49 * (n / 49) + n % 49 = n by omega] at this

end K2

/-- **Main theorem.** For every `n ≥ 20` the numbers `1, 2, ..., n` can be put in a row `l`
    (`l` is a permutation of `[1, 2, ..., n]`) such that every two neighbours sum to `k^2 + 1`
    for some natural number `k`. -/
theorem neighbour_sums_sq_add_one (n : Nat) (hn : 20 ≤ n) :
    ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ i (hi : i + 1 < l.length), ∃ k : Nat, l[i] + l[i+1] = k ^ 2 + 1 := by
  by_cases h : n ≤ 40
  · have := List.all_eq_true.1 K2.small_ok n (List.mem_range'_1.2 (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at this
    exact ⟨K2.small n, K2.perm_range
      (fun y y1 y2 => this.2 y (List.mem_range'_1.2 (by omega))) this.1.2,
      K2.okNb_spec _ this.1.1⟩
  · obtain ⟨σ, Po, Pe, ho, he, po, pe, -⟩ := K2.all_H n (by omega)
    by_cases e : n % 2 = 0
    · have : K2.ev n = n := by unfold K2.ev; omega
      exact ⟨Pe, this ▸ pe, fun i hi => (he.get i hi).1⟩
    · have : K2.od n = n := by unfold K2.od; omega
      exact ⟨Po, this ▸ po, fun i hi => (ho.get i hi).1⟩

/-- The statement is about the list one expects. -/
example : List.range' 1 5 = [1, 2, 3, 4, 5] := rfl

#print axioms neighbour_sums_sq_add_one
#print axioms no_ordering_17_18_19
