import K2C.CheckG
/-
  Part 8: from `H` to orderings of whole intervals (the core is attached), from orderings of
  intervals to orderings of `1..n`, and the two zigzag cases `n = c-1`, `n = c`.
-/
namespace K2C

theorem Walk.mono {α : Type} {R S : α → α → Prop} (h : ∀ a b, R a b → S a b) {a b : α} {l : List α}
    (w : Walk R a b l) : Walk S a b l := by
  induction w with
  | one a => exact .one a
  | cons r _ ih => exact .cons (h _ _ r) ih

theorem Rel.weak {f : Bool} {σ : Int → Bool} (τ : Int → Bool) (a b : Int) (h : Rel f σ a b) :
    Rel false τ a b := ⟨h.1, by simp⟩

/-- attach the core in front of a path that starts at `p` or `q` -/
theorem attach {pn A B : Nat} (hp : pn ≤ 1) (hA : A % 2 = pn) (hA2 : 2 + pn ≤ A) (hB2 : 2 + pn ≤ B)
    {σ : Int → Bool} {a b : Int} (ha : a = 4 + pn ∨ a = 10 + pn)
    (h : Path true σ (SH pn A B) a b) : Ord A B := by
  obtain ⟨l, nd, mem, w⟩ := h
  have w := w.mono (Rel.weak σ)
  have sq : ∀ (x y : Int) (k : Nat), x + y = 2 * ((k * k : Nat) : Int) → Rel false σ x y :=
    fun x y k h => ⟨⟨k, h⟩, by simp⟩
  rcases (by omega : pn = 0 ∨ pn = 1) with e | e
  · subst e
    have r : Rel false σ (-2) a := by
      rcases ha with e | e
      · exact sq _ _ 1 (by rw [e]; decide)
      · exact sq _ _ 2 (by rw [e]; decide)
    refine ⟨false, σ, 0, b, 0 :: 2 :: -2 :: l, ?_, ?_,
      .cons (sq _ _ 1 (by decide)) (.cons (sq _ _ 0 (by decide)) (.cons r w))⟩
    · have n : ∀ z ∈ l, z ≠ 0 ∧ z ≠ 2 ∧ z ≠ -2 := by
        intro z hz; have := (mem z).1 hz; unfold SH at this; omega
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨by decide, by decide, fun h => (n _ h).1 rfl⟩, ⟨by decide, fun h => (n _ h).2.1 rfl⟩,
        fun h => (n _ h).2.2 rfl, nd⟩
    · intro z
      simp only [List.mem_cons, mem]
      unfold SH
      constructor
      · rintro (h | h | h | h) <;> refine ⟨?_, ?_, ?_⟩ <;> omega
      · rintro ⟨h1, h2, h3⟩; omega
  · subst e
    have r : Rel false σ (-3) a := by
      rcases ha with e | e
      · exact sq _ _ 1 (by rw [e]; decide)
      · exact sq _ _ 2 (by rw [e]; decide)
    refine ⟨false, σ, 1, b, 1 :: -1 :: 3 :: -3 :: l, ?_, ?_,
      .cons (sq _ _ 0 (by decide)) (.cons (sq _ _ 1 (by decide))
        (.cons (sq _ _ 0 (by decide)) (.cons r w)))⟩
    · have n : ∀ z ∈ l, z ≠ 1 ∧ z ≠ -1 ∧ z ≠ 3 ∧ z ≠ -3 := by
        intro z hz; have := (mem z).1 hz; unfold SH at this; omega
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨by decide, by decide, by decide, fun h => (n _ h).1 rfl⟩,
        ⟨by decide, by decide, fun h => (n _ h).2.1 rfl⟩,
        ⟨by decide, fun h => (n _ h).2.2.1 rfl⟩, fun h => (n _ h).2.2.2 rfl, nd⟩
    · intro z
      simp only [List.mem_cons, mem]
      unfold SH
      constructor
      · rintro (h | h | h | h | h) <;> refine ⟨?_, ?_, ?_⟩ <;> omega
      · rintro ⟨h1, h2, h3⟩; omega

theorem tend_start (pn e : Nat) : (tend pn e).1.1 = 4 + pn ∨ (tend pn e).1.1 = 10 + pn := by
  match e with
  | 0 => exact .inl rfl
  | 1 => exact .inl rfl
  | _ + 2 => exact .inr rfl

/-- Lemma 0 -/
theorem H.ord {pn A B : Nat} (h : H pn A B) (hp : pn ≤ 1) (hA : A % 2 = pn)
    (hA2 : 2 + pn ≤ A) (hB2 : 2 + pn ≤ B) : Ord A B ∧ Ord ((A + 2 : Nat) : Int) B := by
  obtain ⟨σ, c, _, _, _, hP⟩ := h
  refine ⟨attach hp hA hA2 hB2 (tend_start _ _) ((hP false false).congr fun z => ?_),
    attach (A := A + 2) hp (by omega) (by omega) hB2 (tend_start _ _) ((hP true false).congr fun z => ?_)⟩
  · simp [b2]
  · simp [b2]

/-! ### back to `1..n` -/

/-- the statement of the theorem for one pair `(c, n)` -/
def Good (c n : Nat) : Prop :=
  ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
    ∀ i (hi : i + 1 < l.length), ∃ k : Nat, l[i] + l[i+1] = k ^ 2 + c

theorem perm_of_mem : ∀ (s l : List Nat), l.Nodup → s.Nodup → (∀ x, x ∈ l ↔ x ∈ s) → l.Perm s
  | [], l, _, _, h => by
    cases l with
    | nil => exact .refl _
    | cons a l => exact absurd ((h a).1 (by simp)) (by simp)
  | a :: s, l, hl, hs, h => by
    have ha : a ∈ l := (h a).2 (by simp)
    rw [List.nodup_cons] at hs
    refine (List.perm_cons_erase ha).trans (.cons a (perm_of_mem s _ (hl.erase a) hs.2 fun x => ?_))
    rw [hl.mem_erase_iff, h, List.mem_cons]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h2 h1
      · exact h2
    · intro hx; exact ⟨fun e => hs.1 (e ▸ hx), .inr hx⟩

theorem good_of_walk {c n : Nat} {a b : Nat} {l : List Nat} (nd : l.Nodup)
    (mem : ∀ x, x ∈ l ↔ 1 ≤ x ∧ x ≤ n) (w : Walk (fun x y => ∃ k : Nat, x + y = k ^ 2 + c) a b l) :
    Good c n := by
  refine ⟨l, ?_, w.get⟩
  have mr : ∀ x, x ∈ List.range' 1 n ↔ 1 ≤ x ∧ x ≤ n := by
    intro x; rw [List.mem_range'_1]; omega
  exact perm_of_mem _ _ nd (List.nodup_range' 1) (fun x => (mem x).trans (mr x).symm)

theorem Ord.good {A B : Nat} (h : Ord A B) (hAB : A % 2 = B % 2) : Good (A + 2) ((A + B) / 2 + 1) := by
  obtain ⟨f, σ, a, b, l, nd, mem, w⟩ := h
  have hx : ∀ z ∈ l, ∃ x : Nat, z = 2 * (x : Int) - ((A + 2 : Nat) : Int) ∧ 1 ≤ x := by
    intro z hz
    have := (mem z).1 hz
    exact ⟨((z + ((A + 2 : Nat) : Int)) / 2).toNat, by omega, by omega⟩
  let g : Int → Nat := fun z => ((z + ((A + 2 : Nat) : Int)) / 2).toNat
  have hg : ∀ z ∈ l, z = 2 * (g z : Int) - ((A + 2 : Nat) : Int) := by
    intro z hz
    obtain ⟨x, e, _⟩ := hx z hz
    simp only [g]; omega
  refine good_of_walk (l := l.map g) ?_ ?_
    (w.map (S := fun x y => ∃ k : Nat, x + y = k ^ 2 + (A + 2)) g ?_)
  · unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ nd
    intro x y hx hy hxy e
    have := hg x hx; have := hg y hy
    rw [e] at *; omega
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have := (mem z).1 hz
      simp only [g]; omega
    · intro h
      refine ⟨2 * (x : Int) - ((A + 2 : Nat) : Int), (mem _).2 (by omega), ?_⟩
      simp only [g]; omega
  · rintro x y hx hy ⟨⟨k, hk⟩, _⟩
    have := hg x hx; have := hg y hy
    refine ⟨k, ?_⟩
    rw [Nat.pow_two]
    omega

/-- the zigzag `lo, hi, lo+1, hi-1, ..` on `lo, .., lo+k-1`; its sums are `c` and `c+1` -/
theorem zigzag (c : Nat) : ∀ k lo : Nat, 1 ≤ k → 2 * lo + k = c + 1 →
    ∃ (l : List Nat) (b : Nat), l.Nodup ∧ (∀ x, x ∈ l ↔ lo ≤ x ∧ x < lo + k) ∧
      Walk (fun x y => x + y = c ∨ x + y = c + 1) lo b l
  | 0, _, h, _ => by omega
  | 1, lo, _, _ => ⟨[lo], lo, by simp, fun x => by simp; omega, .one lo⟩
  | 2, lo, _, e => by
    refine ⟨[lo, lo + 1], lo + 1, by simp, fun x => by simp; omega, .cons (.inl (by omega)) (.one _)⟩
  | k + 3, lo, _, e => by
    obtain ⟨l, b, nd, mem, w⟩ := zigzag c (k + 1) (lo + 1) (by omega) (by omega)
    refine ⟨lo :: (lo + k + 2) :: l, b, ?_, ?_, .cons (.inl (by omega)) (.cons (.inr (by omega)) w)⟩
    · simp only [List.nodup_cons, List.mem_cons, mem, not_or]
      exact ⟨by omega, by omega, nd⟩
    · intro x; simp only [List.mem_cons, mem]; omega

theorem good_zig0 {c : Nat} (hc : 2 ≤ c) : Good c (c - 1) := by
  obtain ⟨l, b, nd, mem, w⟩ := zigzag c (c - 1) 1 (by omega) (by omega)
  refine good_of_walk nd (fun x => (mem x).trans (by omega)) (w.mono ?_)
  rintro x y (h | h)
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩

theorem good_zig1 {c : Nat} (hc : 2 ≤ c) : Good c c := by
  obtain ⟨l, b, nd, mem, w⟩ := zigzag c (c - 1) 1 (by omega) (by omega)
  refine good_of_walk (l := c :: l) (a := c) (b := b) ?_ ?_ (.cons ⟨1, by omega⟩ (w.mono ?_))
  · rw [List.nodup_cons, mem]; exact ⟨by omega, nd⟩
  · intro x; rw [List.mem_cons, mem]; omega
  · rintro x y (h | h)
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩

/-- the easy direction: if `n ≤ c-2` then `1` has no neighbour -/
theorem not_good {c n : Nat} (hn : 2 ≤ n) (hc : n + 1 < c) : ¬ Good c n := by
  rintro ⟨l, p, h⟩
  have hl : l.length = n := by rw [p.length_eq]; simp
  have m1 : 1 ∈ l := p.mem_iff.2 (by rw [List.mem_range'_1]; omega)
  have le : ∀ i (hi : i < l.length), l[i] ≤ n := by
    intro i hi
    have := p.mem_iff.1 (List.getElem_mem hi)
    rw [List.mem_range'_1] at this; omega
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem m1
  by_cases h1 : i + 1 < l.length
  · obtain ⟨k, hk⟩ := h i h1
    have := le (i + 1) h1
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨k, hk⟩ := h j hi
    have := le j (by omega)
    omega

end K2C
