import K2C.Data
/-
  Part 9a: which pairs the base has to contain; `covT` agrees with the list of base segments.
-/
set_option maxRecDepth 100000
namespace K2C

/-- exceptional pairs -/
def exc (A B : Nat) : Bool := Nat.testBit (excT.getD A 0) B
/-- `X = 9 (pa X) + 8 + 2 s`, `0 ≤ s ≤ 8` -/
def pa (pn X : Nat) : Nat := 2 * ((X - 9 * pn - 8) / 18) + pn
/-- the pairs that must be in the base -/
def dom (A B : Nat) : Bool :=
  if B < A + 72 then decide (A < jT.getD (32 * (A % 2) + ((B - A) / 2 - 4)) 0)
  else if A ≤ 42 - 9 * (A % 2) then decide (B < 890 + 9 * (A % 2))
  else exc (pa (A % 2) A) (pa (A % 2) B)

/-- compares the table `covT` with the list of segments (which is sorted by `A`) -/
def covGo : List (Nat × Nat × Nat) → Nat → Nat → Bool
  | [], A, M => (covT.getD A 0 == M) && (covT.length == A + 1)
  | s :: L, A, M =>
    if s.1 == A then covGo L A (M ||| rm s.2.1 (s.2.2 - s.2.1))
    else (covT.getD A 0 == M) && (s.1 == A + 1) && covGo L (A + 1) (rm s.2.1 (s.2.2 - s.2.1))

theorem covGo_spec : ∀ (L : List (Nat × Nat × Nat)) (A M : Nat), covGo L A M = true →
    ∀ A' i, A ≤ A' → (covT.getD A' 0).testBit i = true →
      (A' = A ∧ M.testBit i = true) ∨ ∃ s ∈ L, s.1 = A' ∧ s.2.1 ≤ i ∧ i < s.2.2
  | [], A, M, h, A', i, h1, h2 => by
    simp only [covGo, Bool.and_eq_true, beq_iff_eq] at h
    by_cases e : A' = A
    · subst e; rw [h.1] at h2; exact .inl ⟨rfl, h2⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h2
      simp at h2
  | s :: L, A, M, h, A', i, h1, h2 => by
    unfold covGo at h
    split at h
    · rename_i e
      have e := eq_of_beq e
      rcases covGo_spec L A _ h A' i h1 h2 with ⟨a, b⟩ | ⟨t, ht, b⟩
      · rw [Nat.testBit_or, Bool.or_eq_true, rm_bit] at b
        rcases b with b | b
        · exact .inl ⟨a, b⟩
        · exact .inr ⟨s, by simp, by omega, b.1, by omega⟩
      · exact .inr ⟨t, by simp [ht], b⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h3, h4⟩, h5⟩ := h
      by_cases e : A' = A
      · subst e; rw [h3] at h2; exact .inl ⟨rfl, h2⟩
      · rcases covGo_spec L (A + 1) _ h5 A' i (by omega) h2 with ⟨a, b⟩ | ⟨t, ht, b⟩
        · rw [rm_bit] at b
          exact .inr ⟨s, by simp, by omega, b.1, by omega⟩
        · exact .inr ⟨t, by simp [ht], b⟩

theorem covT_ok : covGo segs 3 0 = true := by decide +kernel

/-- every pair that must be in the base and is not exceptional is there (for one `A`) -/
def covA (A : Nat) : Bool := (List.range 460).all fun i => Nat.testBit (covT.getD A 0) (A % 2 + 2 * i) ||
  !(decide (4 ≤ A + A % 2) && decide (A + 8 ≤ A % 2 + 2 * i) &&
    dom A (A % 2 + 2 * i) && !exc A (A % 2 + 2 * i))

end K2C
