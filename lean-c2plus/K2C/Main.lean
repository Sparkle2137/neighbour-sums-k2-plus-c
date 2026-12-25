import K2C.Cov0
import K2C.Cov1
import K2C.Cov2
import K2C.Cov3
import K2C.Joins
import K2C.Shape
/-
  Part 9: the induction and the main theorem.
-/
namespace K2C

/-- every pair that must be in the base and is not exceptional is there -/
theorem cover_ok {A : Nat} (h : A < 340) : covA A = true := by
  by_cases h0 : 0 ≤ A ∧ A < 17
  · exact List.all_eq_true.1 cov_0 A (by rw [List.mem_range'_1]; omega)
  by_cases h1 : 17 ≤ A ∧ A < 34
  · exact List.all_eq_true.1 cov_1 A (by rw [List.mem_range'_1]; omega)
  by_cases h2 : 34 ≤ A ∧ A < 51
  · exact List.all_eq_true.1 cov_2 A (by rw [List.mem_range'_1]; omega)
  by_cases h3 : 51 ≤ A ∧ A < 68
  · exact List.all_eq_true.1 cov_3 A (by rw [List.mem_range'_1]; omega)
  by_cases h4 : 68 ≤ A ∧ A < 85
  · exact List.all_eq_true.1 cov_4 A (by rw [List.mem_range'_1]; omega)
  by_cases h5 : 85 ≤ A ∧ A < 102
  · exact List.all_eq_true.1 cov_5 A (by rw [List.mem_range'_1]; omega)
  by_cases h6 : 102 ≤ A ∧ A < 119
  · exact List.all_eq_true.1 cov_6 A (by rw [List.mem_range'_1]; omega)
  by_cases h7 : 119 ≤ A ∧ A < 136
  · exact List.all_eq_true.1 cov_7 A (by rw [List.mem_range'_1]; omega)
  by_cases h8 : 136 ≤ A ∧ A < 153
  · exact List.all_eq_true.1 cov_8 A (by rw [List.mem_range'_1]; omega)
  by_cases h9 : 153 ≤ A ∧ A < 170
  · exact List.all_eq_true.1 cov_9 A (by rw [List.mem_range'_1]; omega)
  by_cases h10 : 170 ≤ A ∧ A < 187
  · exact List.all_eq_true.1 cov_10 A (by rw [List.mem_range'_1]; omega)
  by_cases h11 : 187 ≤ A ∧ A < 204
  · exact List.all_eq_true.1 cov_11 A (by rw [List.mem_range'_1]; omega)
  by_cases h12 : 204 ≤ A ∧ A < 221
  · exact List.all_eq_true.1 cov_12 A (by rw [List.mem_range'_1]; omega)
  by_cases h13 : 221 ≤ A ∧ A < 238
  · exact List.all_eq_true.1 cov_13 A (by rw [List.mem_range'_1]; omega)
  by_cases h14 : 238 ≤ A ∧ A < 255
  · exact List.all_eq_true.1 cov_14 A (by rw [List.mem_range'_1]; omega)
  by_cases h15 : 255 ≤ A ∧ A < 272
  · exact List.all_eq_true.1 cov_15 A (by rw [List.mem_range'_1]; omega)
  by_cases h16 : 272 ≤ A ∧ A < 289
  · exact List.all_eq_true.1 cov_16 A (by rw [List.mem_range'_1]; omega)
  by_cases h17 : 289 ≤ A ∧ A < 306
  · exact List.all_eq_true.1 cov_17 A (by rw [List.mem_range'_1]; omega)
  by_cases h18 : 306 ≤ A ∧ A < 323
  · exact List.all_eq_true.1 cov_18 A (by rw [List.mem_range'_1]; omega)
  by_cases h19 : 323 ≤ A ∧ A < 340
  · exact List.all_eq_true.1 cov_19 A (by rw [List.mem_range'_1]; omega)
  omega

theorem exc_table : (excT.all fun M => decide (M < 2 ^ 86)) = true := by decide +kernel
theorem exc_len : excT.length = 30 := by decide +kernel
theorem jT_table : (jT.all fun J => decide (J ≤ 320)) = true := by decide +kernel

theorem getD_all {p : Nat → Bool} {L : List Nat} (h : L.all p = true) (h0 : p 0 = true) (i : Nat) :
    p (L.getD i 0) = true := by
  rw [List.getD_eq_getElem?_getD]
  cases e : L[i]? with
  | none => exact h0
  | some x => exact List.all_eq_true.1 h x (List.mem_of_getElem? e)

theorem exc_bound {A B : Nat} (h : exc A B = true) : A < 30 ∧ B < 86 := by
  unfold exc at h
  constructor
  · rcases Nat.lt_or_ge A 30 with g | g
    · exact g
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [exc_len]; exact g)] at h
      simp at h
  · rcases Nat.lt_or_ge B 86 with g | g
    · exact g
    · have := getD_all (p := fun M => decide (M < 2 ^ 86)) exc_table (by decide) A
      simp only [decide_eq_true_eq] at this
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) g))] at h
      simp at h

theorem base {A B : Nat} (h4 : 4 ≤ A + A % 2) (h8 : A + 8 ≤ B) (hp : B % 2 = A % 2)
    (hd : dom A B = true) (he : exc A B = false) : H (A % 2 : Nat) A B := by
  have hAB : A < 340 ∧ B < 920 := by
    unfold dom at hd
    split at hd
    · have := getD_all (p := fun J => decide (J ≤ 320)) jT_table (by decide)
        (32 * (A % 2) + ((B - A) / 2 - 4))
      simp only [decide_eq_true_eq] at this hd
      omega
    · split at hd
      · simp only [decide_eq_true_eq] at hd; omega
      · have := exc_bound hd; unfold pa at this; omega
  have h2 := List.all_eq_true.1 (cover_ok hAB.1) (B / 2) (List.mem_range.2 (by omega))
  have e : A % 2 + 2 * (B / 2) = B := by omega
  rw [e, hd, he] at h2
  simp only [h4, h8, decide_true, Bool.and_self, Bool.not_false, Bool.not_true, Bool.or_false] at h2
  rcases covGo_spec segs 3 0 covT_ok A B (by omega) h2 with ⟨_, h⟩ | ⟨s, hs, e1, e2, e3⟩
  · simp at h
  have := segs_ok s hs B e2 e3 (by rw [e1]; exact hp)
  rw [e1] at this; exact this

/-- Proposition B, first part -/
theorem mainG {pn : Nat} (hp : pn ≤ 1) (B : Nat) (h : 98 + pn ≤ B) (hB : B % 2 = pn) : G pn B := by
  induction B using Nat.strongRecOn with
  | ind B ih =>
    by_cases h1 : B < 890 + 9 * pn
    · rcases (by omega : pn = 0 ∨ pn = 1) with e | e <;> subst e
      · exact gbase0 B h (by omega) hB
      · exact gbase1 B h (by omega) hB
    · obtain ⟨σ, c, hσ, hq, hP⟩ := ih (pa pn B) (by unfold pa; omega) (by unfold pa; omega)
        (by unfold pa; omega)
      let s := (B - 9 * pn - 8) % 18 / 2
      obtain ⟨R, hR⟩ := JoinsG_all (18 * pn + 9 * c.toNat + s) (by
        have : c.toNat ≤ 1 := by cases c <;> decide
        simp only [s]; omega)
      have hc : c.toNat ≤ 1 := by cases c <;> decide
      have hs : s ≤ 8 := by simp only [s]; omega
      have e1 : (18 * pn + 9 * c.toNat + s) / 18 = pn := by omega
      have e2 : (18 * pn + 9 * c.toNat + s) / 9 % 2 = c.toNat := by omega
      have e3 : (18 * pn + 9 * c.toNat + s) % 9 = s := by omega
      have e4 : (c.toNat == 1) = c := by cases c <;> rfl
      unfold fG at hR
      rw [e1, e2, e3, e4] at hR
      have := stepG (par := pn) (by omega) rfl (b := pa pn B) (s := s) (by unfold pa; omega)
        (by unfold pa; omega) (by omega) (by omega) hR hσ hq hP
      have e : (9 * ((pa pn B : Nat) : Int) + 8 + 2 * (s : Int)) = (B : Int) := by
        simp only [s]; unfold pa; omega
      rw [e] at this; exact this

/-- Proposition B, second part -/
theorem mainGH {A B : Nat} (h4 : 4 ≤ A + A % 2) (hA : A ≤ 42 - 9 * (A % 2)) (hB : 890 + 9 * (A % 2) ≤ B)
    (hp : B % 2 = A % 2) : H (A % 2 : Nat) A B := by
  obtain ⟨σ, c, hσ, hq, hP⟩ := mainG (pn := A % 2) (by omega) (pa (A % 2) B) (by unfold pa; omega)
    (by unfold pa; omega)
  let s := (B - 9 * (A % 2) - 8) % 18 / 2
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  have hs : s ≤ 8 := by simp only [s]; omega
  obtain ⟨R, hR⟩ := JoinsGH_all (18 * A + 9 * c.toNat + s) (by omega)
  have e1 : (18 * A + 9 * c.toNat + s) / 18 = A := by omega
  have e2 : (18 * A + 9 * c.toNat + s) / 9 % 2 = c.toNat := by omega
  have e3 : (18 * A + 9 * c.toNat + s) % 9 = s := by omega
  have e4 : (c.toNat == 1) = c := by cases c <;> rfl
  unfold fGH at hR
  rw [e1, e2, e3, e4] at hR
  have := stepGH (par := (A % 2 : Nat)) (pn := A % 2) (by omega) rfl (b := pa (A % 2) B) (s := s) (by omega)
    (by omega) (by omega) (by unfold pa; omega) (by unfold pa; omega) (by omega) (by omega) hR hσ hq hP
  have e : (9 * ((pa (A % 2) B : Nat) : Int) + 8 + 2 * (s : Int)) = (B : Int) := by
    simp only [s]; unfold pa; omega
  rw [e] at this; exact this

/-- there are only four sign cases -/
theorem four (c : Nat) : ∃ c' < 4, cty c' = cty c ∧ csm c' = csm c ∧ csp c' = csp c := by
  match c with
  | 0 => exact ⟨0, by omega, rfl, rfl, rfl⟩
  | 1 => exact ⟨1, by omega, rfl, rfl, rfl⟩
  | 2 => exact ⟨2, by omega, rfl, rfl, rfl⟩
  | n + 3 =>
    refine ⟨3, by omega, ?_, rfl, rfl⟩
    funext i j; cases i <;> cases j <;> rfl

/-- `H(a,b)` for all pairs that are not exceptional -/
theorem mainH (N : Nat) : ∀ A B : Nat, A + B ≤ N → 4 ≤ A + A % 2 → A + 8 ≤ B → B % 2 = A % 2 →
    exc A B = false → H (A % 2 : Nat) A B := by
  induction N with
  | zero => intro A B h; omega
  | succ N ih =>
    intro A B hN h4 h8 hp he
    cases hd : dom A B with
    | true => exact base h4 h8 hp hd he
    | false =>
      unfold dom at hd
      split at hd
      · simp only [decide_eq_false_iff_not, Nat.not_lt] at hd
        have := pumpAll (pn := A % 2) (m := (B - A) / 2) (by omega) (by omega) (by omega) A rfl hd
        have e : A + 2 * ((B - A) / 2) = B := by omega
        rw [e] at this; exact this
      · split at hd
        · simp only [decide_eq_false_iff_not, Nat.not_lt] at hd
          exact mainGH h4 (by assumption) hd hp
        · rename_i h1 h2
          have q : ∀ X, X % 2 = A % 2 → 35 ≤ X + A % 2 → pa (A % 2) X % 2 = A % 2 := by
            intro X _ _; unfold pa; omega
          have qa := q A rfl (by omega)
          have := ih (pa (A % 2) A) (pa (A % 2) B) (by unfold pa; omega) (by rw [qa]; unfold pa; omega)
            (by unfold pa; omega) (by rw [q B hp (by omega), qa]) hd
          rw [qa] at this
          obtain ⟨σ, c0, hσ, hm, hq, hP⟩ := this
          obtain ⟨c, hc, c1, c2, c3⟩ := four c0
          rw [← c2] at hm; rw [← c3] at hq; rw [← c1] at hP
          let s := (A - 9 * (A % 2) - 8) % 18 / 2
          let t := (B - 9 * (A % 2) - 8) % 18 / 2
          have hs : s ≤ 8 := by simp only [s]; omega
          have ht : t ≤ 8 := by simp only [t]; omega
          obtain ⟨R, hR⟩ := JoinsH_all (324 * (A % 2) + 81 * c + 9 * s + t) (by omega)
          have e1 : (324 * (A % 2) + 81 * c + 9 * s + t) / 324 = A % 2 := by omega
          have e2 : (324 * (A % 2) + 81 * c + 9 * s + t) / 81 % 4 = c := by omega
          have e3 : (324 * (A % 2) + 81 * c + 9 * s + t) / 9 % 9 = s := by omega
          have e4 : (324 * (A % 2) + 81 * c + 9 * s + t) % 9 = t := by omega
          unfold fH at hR
          rw [e1, e2, e3, e4] at hR
          have := stepH (par := (A % 2 : Nat)) (pn := A % 2) (by omega) rfl (a := pa (A % 2) A)
            (b := pa (A % 2) B) (s := s) (t := t) (by omega) (by unfold pa; omega)
            (by unfold pa; omega) (by unfold pa; omega) (by omega) (by omega) (by omega) (by omega)
            hR hσ hm hq hP
          have ea : (9 * ((pa (A % 2) A : Nat) : Int) + 8 + 2 * (s : Int)) = (A : Int) := by
            simp only [s]; unfold pa; omega
          have eb : (9 * ((pa (A % 2) B : Nat) : Int) + 8 + 2 * (t : Int)) = (B : Int) := by
            simp only [t]; unfold pa; omega
          rw [ea, eb] at this; exact this

/-! ### small cases -/

def plainHas (A B : Nat) : Bool := plainL.any fun s => s.1 == A && s.2.1 == B

theorem plain_ord {A B : Nat} (h : plainHas A B = true) : Ord A B := by
  obtain ⟨s, hs, e⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  have := allP_spec plainL plain_ok s hs
  rw [e.1, e.2] at this; exact this

theorem small_exc : ((List.range 30).all fun A => (List.range 86).all fun B =>
    !(decide (6 ≤ A) && decide (A + 8 ≤ B) && (B % 2 == A % 2) && exc A B) || plainHas A B) = true := by
  decide +kernel
theorem small_two : ((List.range 128).all fun A => decide (A < 6) || plainHas A (A + 4)) = true := by
  decide +kernel
theorem small_three : ((List.range 40).all fun A =>
    decide (A < 6) || !exc (A - 2) (A + 6) || plainHas A (A + 6)) = true := by decide +kernel

theorem ord_all {A B : Nat} (h6 : 6 ≤ A) (h : A + 4 ≤ B) (hp : B % 2 = A % 2) : Ord A B := by
  by_cases h2 : B = A + 4
  · subst h2
    by_cases h1 : A < 128
    · have := List.all_eq_true.1 small_two A (List.mem_range.2 h1)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      exact plain_ord (this.resolve_left (by omega))
    · exact fam_two A (by omega)
  by_cases h3 : B = A + 6
  · subst h3
    cases he : exc (A - 2) (A + 6) with
    | true =>
      have hb := exc_bound he
      have := List.all_eq_true.1 small_three A (List.mem_range.2 (by omega))
      simp only [he, Bool.or_eq_true, decide_eq_true_eq, Bool.not_true, Bool.false_eq_true, or_false] at this
      exact plain_ord (this.resolve_left (by omega))
    | false =>
      have := (mainH _ (A - 2) (A + 6) (Nat.le_refl _) (by omega) (by omega) (by omega) he).ord
        (by omega) rfl (by omega) (by omega)
      have e : A - 2 + 2 = A := by omega
      rw [e] at this; exact this.2
  cases he : exc A B with
  | true =>
    have hb := exc_bound he
    have := List.all_eq_true.1 (List.all_eq_true.1 small_exc A (List.mem_range.2 hb.1)) B
      (List.mem_range.2 hb.2)
    have h8 : A + 8 ≤ B := by omega
    simp only [he, h6, h8, hp, beq_self_eq_true, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_or] at this
    exact plain_ord this
  | false =>
    exact ((mainH _ A B (Nat.le_refl _) (by omega) (by omega) hp he).ord (by omega) rfl
      (by omega) (by omega)).1

end K2C

/-- **Main theorem.** Let `c ≥ 8` and `n ≥ 2`. The numbers `1, 2, ..., n` can be put in a row `l`
    (`l` is a permutation of `[1, 2, ..., n]`) such that every two neighbours sum to `k^2 + c` for
    some natural number `k` if and only if `n ≥ c - 1`. -/
theorem neighbour_sums_sq_add (c n : Nat) (hc : 8 ≤ c) (hn : 2 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ i (hi : i + 1 < l.length), ∃ k : Nat, l[i] + l[i+1] = k ^ 2 + c) ↔ c - 1 ≤ n := by
  constructor
  · intro h
    rcases Nat.lt_or_ge (n + 1) c with g | g
    · exact absurd h (K2C.not_good hn g)
    · omega
  · intro h
    show K2C.Good c n
    by_cases h0 : n = c - 1
    · subst h0; exact K2C.good_zig0 (by omega)
    by_cases h1 : n = c
    · subst h1; exact K2C.good_zig1 (by omega)
    · have := (K2C.ord_all (A := c - 2) (B := 2 * n - c) (by omega) (by omega) (by omega)).good (by omega)
      have e1 : c - 2 + 2 = c := by omega
      have e2 : (c - 2 + (2 * n - c)) / 2 + 1 = n := by omega
      rw [e1, e2] at this; exact this

/-- The statement is about the list one expects. -/
example : List.range' 1 5 = [1, 2, 3, 4, 5] := rfl

#print axioms neighbour_sums_sq_add
