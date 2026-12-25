import K2C.GO
import K2C.JoinsGO
import K2C.SmallData2
import K2C.SmallData3
import K2C.SmallData4
import K2C.SmallData5
import K2C.SmallData6
import K2C.SmallData7
import K2C.SmallImp
/-
  Part 12: the complete answer for c = 2, ..., 7.
-/
set_option maxRecDepth 100000
namespace K2C

/-- one plain path on `[-A, B]` for every large `B` -/
theorem mainGO {A B : Nat} (hA : A ≤ 5) (hB : 890 + 9 * (A % 2) ≤ B) (hp : B % 2 = A % 2) :
    Ord (A : Int) (B : Int) := by
  obtain ⟨σ, c, hσ, hq, hP⟩ := mainG (pn := A % 2) (by omega) (pa (A % 2) B) (by unfold pa; omega)
    (by unfold pa; omega)
  let s := (B - 9 * (A % 2) - 8) % 18 / 2
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  have hs : s ≤ 8 := by simp only [s]; omega
  obtain ⟨R, hR⟩ := JoinsGO_all (18 * A + 9 * c.toNat + s) (by omega)
  have e1 : (18 * A + 9 * c.toNat + s) / 18 = A := by omega
  have e2 : (18 * A + 9 * c.toNat + s) / 9 % 2 = c.toNat := by omega
  have e3 : (18 * A + 9 * c.toNat + s) % 9 = s := by omega
  have e4 : (c.toNat == 1) = c := by cases c <;> rfl
  unfold fGO at hR
  rw [e1, e2, e3, e4] at hR
  have := stepGO (par := (A % 2 : Nat)) (pn := A % 2) (by omega) rfl (b := pa (A % 2) B) (s := s)
    (by omega) (by omega) (by unfold pa; omega) (by unfold pa; omega) (by omega) (by omega) hR hσ hq hP
  have e : (9 * ((pa (A % 2) B : Nat) : Int) + 8 + 2 * (s : Int)) = (B : Int) := by
    simp only [s]; unfold pa; omega
  rw [e] at this; exact this

theorem good_large {c n : Nat} (h2 : 2 ≤ c) (h7 : c ≤ 7) (hn : 456 ≤ n) : Good c n := by
  have := (mainGO (A := c - 2) (B := 2 * n - c) (by omega) (by omega) (by omega)).good (by omega)
  have e1 : c - 2 + 2 = c := by omega
  have e2 : (c - 2 + (2 * n - c)) / 2 + 1 = n := by omega
  rw [e1, e2] at this; exact this

theorem good_tail {c n : Nat} (h2 : 2 ≤ c) (h7 : c ≤ 7) (seg : ∀ n, 21 ≤ n → n ≤ 455 → Good c n)
    (hn : 21 ≤ n) : Good c n := by
  by_cases h : n ≤ 455
  · exact seg n hn h
  · exact good_large h2 h7 (by omega)

end K2C

open K2C in
/-- **c = 2.** For `n ≥ 2` the numbers `1, ..., n` can be put in a row so that every two
    neighbours sum to `k^2 + 2` if and only if `n = 2`, `15 ≤ n ≤ 18` or `n ≥ 21`. -/
theorem neighbour_sums_sq_add_two (n : Nat) (hn : 2 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ i (hi : i + 1 < l.length), ∃ k : Nat, l[i] + l[i+1] = k ^ 2 + 2) ↔
    n = 2 ∨ (15 ≤ n ∧ n ≤ 18) ∨ 21 ≤ n := by
  show Good 2 n ↔ _
  constructor
  · intro h
    apply Classical.byContradiction
    intro hP
    exact bad2 hn (by omega) (by omega) h
  · rintro (h | h | h)
    · exact seg2_0 n (by omega) (by omega)
    · exact seg2_1 n h.1 h.2
    · exact good_tail (by decide) (by decide) (fun n a b => seg2_2 n a b) h

open K2C in
/-- **c = 3.** For `n ≥ 2` the numbers `1, ..., n` can be put in a row so that every two
    neighbours sum to `k^2 + 3` if and only if `n ≤ 5`, `11 ≤ n ≤ 13`, `16 ≤ n ≤ 18` or `n ≥ 20`. -/
theorem neighbour_sums_sq_add_three (n : Nat) (hn : 2 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ i (hi : i + 1 < l.length), ∃ k : Nat, l[i] + l[i+1] = k ^ 2 + 3) ↔
    n ≤ 5 ∨ (11 ≤ n ∧ n ≤ 13) ∨ (16 ≤ n ∧ n ≤ 18) ∨ 20 ≤ n := by
  show Good 3 n ↔ _
  constructor
  · intro h
    apply Classical.byContradiction
    intro hP
    exact bad3 hn (by omega) (by omega) h
  · rintro (h | h | h | h)
    · exact seg3_0 n hn h
    · exact seg3_1 n h.1 h.2
    · exact seg3_2 n h.1 h.2
    · by_cases h' : n ≤ 455
      · exact seg3_3 n h h'
      · exact good_large (by decide) (by decide) (by omega)

open K2C in
/-- **c = 4.** For `n ≥ 2` the numbers `1, ..., n` can be put in a row so that every two
    neighbours sum to `k^2 + 4` if and only if `3 ≤ n ≤ 4`, `7 ≤ n ≤ 9`, `12 ≤ n ≤ 13` or `n ≥ 15`. -/
theorem neighbour_sums_sq_add_four (n : Nat) (hn : 2 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ i (hi : i + 1 < l.length), ∃ k : Nat, l[i] + l[i+1] = k ^ 2 + 4) ↔
    (3 ≤ n ∧ n ≤ 4) ∨ (7 ≤ n ∧ n ≤ 9) ∨ (12 ≤ n ∧ n ≤ 13) ∨ 15 ≤ n := by
  show Good 4 n ↔ _
  constructor
  · intro h
    apply Classical.byContradiction
    intro hP
    exact bad4 hn (by omega) (by omega) h
  · rintro (h | h | h | h)
    · exact seg4_0 n h.1 h.2
    · exact seg4_1 n h.1 h.2
    · exact seg4_2 n h.1 h.2
    · by_cases h' : n ≤ 455
      · exact seg4_3 n h h'
      · exact good_large (by decide) (by decide) (by omega)

open K2C in
/-- **c = 5.** For `n ≥ 2` the numbers `1, ..., n` can be put in a row so that every two
    neighbours sum to `k^2 + 5` if and only if `4 ≤ n ≤ 6`, `8 ≤ n ≤ 9`, `11 ≤ n ≤ 14` or `n ≥ 16`. -/
theorem neighbour_sums_sq_add_five (n : Nat) (hn : 2 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ i (hi : i + 1 < l.length), ∃ k : Nat, l[i] + l[i+1] = k ^ 2 + 5) ↔
    (4 ≤ n ∧ n ≤ 6) ∨ (8 ≤ n ∧ n ≤ 9) ∨ (11 ≤ n ∧ n ≤ 14) ∨ 16 ≤ n := by
  show Good 5 n ↔ _
  constructor
  · intro h
    apply Classical.byContradiction
    intro hP
    exact bad5 hn (by omega) (by omega) h
  · rintro (h | h | h | h)
    · exact seg5_0 n h.1 h.2
    · exact seg5_1 n h.1 h.2
    · exact seg5_2 n h.1 h.2
    · by_cases h' : n ≤ 455
      · exact seg5_3 n h h'
      · exact good_large (by decide) (by decide) (by omega)

open K2C in
/-- **c = 6.** For `n ≥ 2` the numbers `1, ..., n` can be put in a row so that every two
    neighbours sum to `k^2 + 6` if and only if `5 ≤ n ≤ 10` or `n ≥ 12`. -/
theorem neighbour_sums_sq_add_six (n : Nat) (hn : 2 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ i (hi : i + 1 < l.length), ∃ k : Nat, l[i] + l[i+1] = k ^ 2 + 6) ↔
    (5 ≤ n ∧ n ≤ 10) ∨ 12 ≤ n := by
  show Good 6 n ↔ _
  constructor
  · intro h
    apply Classical.byContradiction
    intro hP
    exact bad6 hn (by omega) (by omega) h
  · rintro (h | h)
    · exact seg6_0 n h.1 h.2
    · by_cases h' : n ≤ 455
      · exact seg6_1 n h h'
      · exact good_large (by decide) (by decide) (by omega)

open K2C in
/-- **c = 7.** For `n ≥ 2` the numbers `1, ..., n` can be put in a row so that every two
    neighbours sum to `k^2 + 7` if and only if `6 ≤ n ≤ 10` or `n ≥ 12`. -/
theorem neighbour_sums_sq_add_seven (n : Nat) (hn : 2 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ i (hi : i + 1 < l.length), ∃ k : Nat, l[i] + l[i+1] = k ^ 2 + 7) ↔
    (6 ≤ n ∧ n ≤ 10) ∨ 12 ≤ n := by
  show Good 7 n ↔ _
  constructor
  · intro h
    apply Classical.byContradiction
    intro hP
    exact bad7 hn (by omega) (by omega) h
  · rintro (h | h)
    · exact seg7_0 n h.1 h.2
    · by_cases h' : n ≤ 455
      · exact seg7_1 n h h'
      · exact good_large (by decide) (by decide) (by omega)

#print axioms neighbour_sums_sq_add_two
#print axioms neighbour_sums_sq_add_three
#print axioms neighbour_sums_sq_add_four
#print axioms neighbour_sums_sq_add_five
#print axioms neighbour_sums_sq_add_six
#print axioms neighbour_sums_sq_add_seven
