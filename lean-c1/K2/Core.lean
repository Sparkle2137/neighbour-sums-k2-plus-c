/-
  Orderings of 1..n whose neighbour sums are all of the form k^2+1.
  Part 1: general lemmas and the induction step  H n → H (49 n + s),  0 ≤ s ≤ 48.
  Only Lean's core library is used (no Mathlib).
-/
namespace K2

/-- `Walk R a b l`: `l` starts at `a`, ends at `b`, and neighbours are related by `R`. -/
inductive Walk (R : Nat → Nat → Prop) : Nat → Nat → List Nat → Prop
  | one (a : Nat) : Walk R a a [a]
  | cons {a b c : Nat} {l : List Nat} : R a b → Walk R b c l → Walk R a c (a :: l)

theorem Walk.append {R : Nat → Nat → Prop} {a b c d : Nat} {l m : List Nat}
    (h : Walk R a b l) (hr : R b c) (h' : Walk R c d m) : Walk R a d (l ++ m) := by
  induction h with
  | one a => exact .cons hr h'
  | cons r _ ih => exact .cons r (ih hr)

theorem Walk.reverse {R : Nat → Nat → Prop} (hs : ∀ a b, R a b → R b a) {a b : Nat}
    {l : List Nat} (h : Walk R a b l) : Walk R b a l.reverse := by
  induction h with
  | one a => exact .one a
  | cons r _ ih => rw [List.reverse_cons]; exact ih.append (hs _ _ r) (.one _)

theorem Walk.map {R S : Nat → Nat → Prop} {g : Nat → Nat} {a b : Nat} {l : List Nat}
    (h : Walk R a b l) (hp : ∀ x ∈ l, 1 ≤ x)
    (hg : ∀ x y, 1 ≤ x → 1 ≤ y → R x y → S (g x) (g y)) :
    Walk S (g a) (g b) (l.map g) := by
  induction h with
  | one a => exact .one _
  | @cons a b c l r h ih =>
    have hb : b ∈ l := by cases h <;> simp
    exact .cons (hg _ _ (hp _ (by simp)) (hp _ (by simp [hb])) r)
      (ih (fun x hx => hp x (by simp [hx])))

theorem Walk.get {R : Nat → Nat → Prop} {a b : Nat} {l : List Nat} (h : Walk R a b l) :
    ∀ i (hi : i + 1 < l.length), R l[i] l[i+1] := by
  induction h with
  | one a => intro i hi; simp at hi
  | @cons a b c l r h ih =>
    intro i hi
    cases i with
    | zero => cases h <;> simpa using r
    | succ i => simpa using ih i (by simpa using hi)

/-- A list of length at most `s.length` which contains the duplicate-free list `s`
    is a permutation of `s`. -/
theorem perm_of_cover : ∀ (s l : List Nat), s.Nodup → (∀ x ∈ s, x ∈ l) →
    l.length ≤ s.length → l.Perm s
  | [], l, _, _, hl => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this; exact .refl _
  | a :: s, l, hn, hc, hl => by
    have ha : a ∈ l := hc a (by simp)
    have h1 : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
    have h2 := List.length_erase_of_mem ha
    rw [List.nodup_cons] at hn
    refine h1.trans (.cons a (perm_of_cover s _ hn.2 ?_ ?_))
    · intro x hx
      have : x ≠ a := fun e => hn.1 (e ▸ hx)
      exact (List.mem_erase_of_ne this).2 (hc x (by simp [hx]))
    · simp at hl; omega

theorem perm_range {l : List Nat} {N : Nat} (hc : ∀ y, 1 ≤ y → y ≤ N → y ∈ l)
    (hl : l.length = N) : l.Perm (List.range' 1 N) := by
  refine perm_of_cover _ _ (List.nodup_range' 1) ?_ (by simp [hl])
  intro x hx
  rw [List.mem_range'_1] at hx
  exact hc x (by omega) (by omega)

/-- Neighbour relation with signs: the sum is `k^2+1` and the signs differ. -/
def R (σ : Nat → Bool) (a b : Nat) : Prop := (∃ k, a + b = k ^ 2 + 1) ∧ σ a = !σ b

theorem R.symm {σ : Nat → Bool} (a b : Nat) (h : R σ a b) : R σ b a := by
  obtain ⟨⟨k, hk⟩, hs⟩ := h
  exact ⟨⟨k, by omega⟩, by rw [hs]; simp⟩

/-- The odd one and the even one of `n`, `n+1`. -/
def od (n : Nat) : Nat := 2 * (n / 2) + 1
def ev (n : Nat) : Nat := 2 * ((n + 1) / 2)

/-- The induction hypothesis: orderings of `1..n` and `1..n+1`, both starting at 1,
    the odd one ending at 3, the even one ending at 2, with one common sign function
    that alternates along both. -/
def H (n : Nat) : Prop := ∃ (σ : Nat → Bool) (Po Pe : List Nat),
  Walk (R σ) 1 3 Po ∧ Walk (R σ) 1 2 Pe ∧
  Po.Perm (List.range' 1 (od n)) ∧ Pe.Perm (List.range' 1 (ev n)) ∧
  σ 1 = true ∧ σ 2 = false ∧ σ 3 = true ∧ σ (n + 1) = (n % 2 == 0)

/-! ### Blowing up by 49 -/

/-- the element of piece `j` (`j = r + 24`) that comes from `x` -/
def up (σ : Nat → Bool) (j x : Nat) : Nat := if σ x then 49 * x + j - 48 else 49 * x - j

/-- the new sign function -/
def sg (σ ε : Nat → Bool) (y : Nat) : Bool :=
  if σ ((y - 1) / 49 + 1) then ε ((y - 1) % 49) else !ε (48 - (y - 1) % 49)

theorem sg_up (σ ε : Nat → Bool) {j x : Nat} (hx : 1 ≤ x) (hj : j ≤ 48) :
    sg σ ε (up σ j x) = if σ x then ε j else !ε j := by
  unfold sg up
  cases h : σ x
  · have h1 : (49 * x - j - 1) / 49 + 1 = x := by omega
    have h2 : 48 - (49 * x - j - 1) % 49 = j := by omega
    simp [h1, h2, h]
  · have h1 : (49 * x + j - 48 - 1) / 49 + 1 = x := by omega
    have h2 : (49 * x + j - 48 - 1) % 49 = j := by omega
    simp [h1, h2, h]

theorem R_up (σ ε : Nat → Bool) {j x y : Nat} (hj : j ≤ 48) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : R σ x y) : R (sg σ ε) (up σ j x) (up σ j y) := by
  obtain ⟨⟨k, hk⟩, hs⟩ := h
  refine ⟨⟨7 * k, ?_⟩, ?_⟩
  · have e : (7 * k) ^ 2 = 49 * k ^ 2 := by rw [Nat.mul_pow]
    rw [e]
    unfold up
    cases h : σ y <;> simp [h] at hs <;> simp [hs] <;> omega
  · rw [sg_up σ ε hx hj, sg_up σ ε hy hj, hs]
    cases σ y <;> simp

/-! ### Joining patterns -/

/-- far end of piece `j` -/
def far (t j : Nat) : Nat := if j < t then 99 + j else 98 - j
def ent (t : Nat) (p : Nat × Bool) : Nat := if p.2 then p.1 + 1 else far t p.1
def ext (t : Nat) (p : Nat × Bool) : Nat := if p.2 then far t p.1 else p.1 + 1
def farc (ε : Nat → Bool) (t j : Nat) : Bool := if j < t then ε j else !ε j
def entc (ε : Nat → Bool) (t : Nat) (p : Nat × Bool) : Bool :=
  if p.2 then ε p.1 else farc ε t p.1
def extc (ε : Nat → Bool) (t : Nat) (p : Nat × Bool) : Bool :=
  if p.2 then farc ε t p.1 else ε p.1

def isSq1 (s : Nat) : Bool := (List.range 20).any fun k => k ^ 2 + 1 == s

theorem isSq1_spec {s : Nat} (h : isSq1 s = true) : ∃ k, s = k ^ 2 + 1 := by
  unfold isSq1 at h
  rw [List.any_eq_true] at h
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, (by simpa using hk : k ^ 2 + 1 = s).symm⟩

/-- all joins are fine and the last number is `z` -/
def okW (ε : Nat → Bool) (t z : Nat) : List (Nat × Bool) → Bool
  | [] => false
  | [p] => decide (p.1 ≤ 48) && ext t p == z
  | p :: q :: W => decide (p.1 ≤ 48) && isSq1 (ext t p + ent t q) &&
      (extc ε t p == !entc ε t q) && okW ε t z (q :: W)

/-- complete check of one pattern -/
def okP (ε : Nat → Bool) (t z : Nat) (W : List (Nat × Bool)) : Bool :=
  okW ε t z W && (W.head?.map (ent t) == some 1) && W.length == 49 &&
  W.countP (fun p => decide (p.1 < t)) == t &&
  (List.range 49).all fun j => W.any fun p => p.1 == j

/-- a piece, in the direction in which it is used -/
def pc (σ : Nat → Bool) (t : Nat) (Po Pe : List Nat) (p : Nat × Bool) : List Nat :=
  if p.2 then ((if p.1 < t then Po else Pe).map (up σ p.1))
  else ((if p.1 < t then Po else Pe).map (up σ p.1)).reverse

section build
variable {σ ε : Nat → Bool} {Po Pe : List Nat} {t : Nat}

theorem pc_walk (ho : Walk (R σ) 1 3 Po) (he : Walk (R σ) 1 2 Pe)
    (hpo : ∀ x ∈ Po, 1 ≤ x) (hpe : ∀ x ∈ Pe, 1 ≤ x)
    (h1 : σ 1 = true) (h2 : σ 2 = false) (h3 : σ 3 = true)
    {p : Nat × Bool} (hp : p.1 ≤ 48) :
    Walk (R (sg σ ε)) (ent t p) (ext t p) (pc σ t Po Pe p) := by
  obtain ⟨j, d⟩ := p
  simp only at hp
  have u1 : up σ j 1 = j + 1 := by simp [up, h1]; omega
  have u2 : up σ j 2 = 98 - j := by simp [up, h2]
  have u3 : up σ j 3 = 99 + j := by simp [up, h3]; omega
  have key : Walk (R (sg σ ε)) (j + 1) (far t j)
      ((if j < t then Po else Pe).map (up σ j)) := by
    by_cases hj : j < t
    · have := ho.map (S := R (sg σ ε)) (g := up σ j) hpo
        (fun x y hx hy h => R_up σ ε hp hx hy h)
      rw [u1, u3] at this
      simpa [far, hj] using this
    · have := he.map (S := R (sg σ ε)) (g := up σ j) hpe
        (fun x y hx hy h => R_up σ ε hp hx hy h)
      rw [u1, u2] at this
      simpa [far, hj] using this
  cases d
  · simpa [ent, ext, pc] using key.reverse R.symm
  · simpa [ent, ext, pc] using key

theorem sg_near (h1 : σ 1 = true) {j : Nat} (hj : j ≤ 48) : sg σ ε (j + 1) = ε j := by
  have := sg_up σ ε (x := 1) (by omega) hj
  have u1 : up σ j 1 = j + 1 := by simp [up, h1]; omega
  rw [u1] at this; simpa [h1] using this

theorem sg_far (h2 : σ 2 = false) (h3 : σ 3 = true) {j : Nat} (hj : j ≤ 48) :
    sg σ ε (far t j) = farc ε t j := by
  unfold far farc
  by_cases h : j < t
  · have := sg_up σ ε (x := 3) (by omega) hj
    have u : up σ j 3 = 99 + j := by simp [up, h3]; omega
    rw [u] at this; simpa [h3, h] using this
  · have := sg_up σ ε (x := 2) (by omega) hj
    have u : up σ j 2 = 98 - j := by simp [up, h2]
    rw [u] at this; simpa [h2, h] using this

theorem sg_ent (h1 : σ 1 = true) (h2 : σ 2 = false) (h3 : σ 3 = true)
    {p : Nat × Bool} (hj : p.1 ≤ 48) : sg σ ε (ent t p) = entc ε t p := by
  unfold ent entc; cases p.2 <;> simp [sg_near h1 hj, sg_far h2 h3 hj]

theorem sg_ext (h1 : σ 1 = true) (h2 : σ 2 = false) (h3 : σ 3 = true)
    {p : Nat × Bool} (hj : p.1 ≤ 48) : sg σ ε (ext t p) = extc ε t p := by
  unfold ext extc; cases p.2 <;> simp [sg_near h1 hj, sg_far h2 h3 hj]

theorem okW_le {z : Nat} : ∀ {W : List (Nat × Bool)}, okW ε t z W = true → ∀ p ∈ W, p.1 ≤ 48
  | [], _, p, hp => by simp at hp
  | [q], h, p, hp => by
    simp [okW] at h; simp at hp; subst hp; exact h.1
  | q :: q' :: W, h, p, hp => by
    simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1.1.1
    · exact okW_le h.2 p hp

theorem join_walk (ho : Walk (R σ) 1 3 Po) (he : Walk (R σ) 1 2 Pe)
    (hpo : ∀ x ∈ Po, 1 ≤ x) (hpe : ∀ x ∈ Pe, 1 ≤ x)
    (h1 : σ 1 = true) (h2 : σ 2 = false) (h3 : σ 3 = true) {z : Nat} :
    ∀ (p : Nat × Bool) (W : List (Nat × Bool)), okW ε t z (p :: W) = true →
      Walk (R (sg σ ε)) (ent t p) z ((p :: W).flatMap (pc σ t Po Pe))
  | p, [], h => by
    simp [okW] at h
    have := pc_walk (ε := ε) (t := t) ho he hpo hpe h1 h2 h3 h.1
    rw [h.2] at this
    simpa using this
  | p, q :: W, h => by
    have hq : q.1 ≤ 48 := okW_le h q (by simp)
    simp only [okW, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hp, hs⟩, hc⟩, hW⟩ := h
    have w1 := pc_walk (ε := ε) (t := t) ho he hpo hpe h1 h2 h3 hp
    have w2 := join_walk ho he hpo hpe h1 h2 h3 q W hW
    rw [List.flatMap_cons]
    refine w1.append ⟨isSq1_spec hs, ?_⟩ w2
    rw [sg_ext h1 h2 h3 hp, sg_ent h1 h2 h3 hq, hc]

theorem pc_length (p : Nat × Bool) :
    (pc σ t Po Pe p).length = if p.1 < t then Po.length else Pe.length := by
  unfold pc; cases p.2 <;> by_cases h : p.1 < t <;> simp [h]

theorem join_length : ∀ W : List (Nat × Bool), (W.flatMap (pc σ t Po Pe)).length =
    W.countP (fun p => decide (p.1 < t)) * Po.length +
    (W.length - W.countP (fun p => decide (p.1 < t))) * Pe.length
  | [] => by simp
  | p :: W => by
    have hle := List.countP_le_length (p := fun p : Nat × Bool => decide (p.1 < t)) (l := W)
    rw [List.flatMap_cons, List.length_append, pc_length, join_length W, List.countP_cons,
      List.length_cons]
    by_cases h : p.1 < t
    · have e : W.length + 1 - (W.countP (fun p => decide (p.1 < t)) + 1) =
        W.length - W.countP (fun p => decide (p.1 < t)) := by omega
      simp only [h, decide_true, if_true, e, Nat.add_mul]; omega
    · have e : W.length + 1 - (W.countP (fun p => decide (p.1 < t)) + 0) =
        (W.length - W.countP (fun p => decide (p.1 < t))) + 1 := by omega
      simp only [h, decide_false, if_false, Bool.false_eq_true, e, Nat.add_mul]; omega

/-- From two orderings and a good pattern one gets an ordering of `1..N`. -/
theorem build (ho : Walk (R σ) 1 3 Po) (he : Walk (R σ) 1 2 Pe) {lo le N z : Nat}
    (hPo : Po.Perm (List.range' 1 lo)) (hPe : Pe.Perm (List.range' 1 le))
    (h1 : σ 1 = true) (h2 : σ 2 = false) (h3 : σ 3 = true)
    {W : List (Nat × Bool)} (hW : okP ε t z W = true)
    (hN : t * lo + (49 - t) * le = N)
    (hc : ∀ y, 1 ≤ y → y ≤ N → ∀ j, up σ j ((y - 1) / 49 + 1) = y → j ≤ 48 →
      (y - 1) / 49 + 1 ≤ if j < t then lo else le) :
    ∃ D : List Nat, Walk (R (sg σ ε)) 1 z D ∧ D.Perm (List.range' 1 N) := by
  simp only [okP, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range] at hW
  obtain ⟨⟨⟨⟨hw, hh⟩, hl⟩, hcount⟩, hall⟩ := hW
  have po : ∀ x ∈ Po, 1 ≤ x := fun x hx => by
    have := hPo.mem_iff.1 hx; rw [List.mem_range'_1] at this; exact this.1
  have pe : ∀ x ∈ Pe, 1 ≤ x := fun x hx => by
    have := hPe.mem_iff.1 hx; rw [List.mem_range'_1] at this; exact this.1
  refine ⟨W.flatMap (pc σ t Po Pe), ?_, ?_⟩
  · cases W with
    | nil => simp at hl
    | cons p W =>
      have e : ent t p = 1 := by simpa using hh
      have := join_walk ho he po pe h1 h2 h3 p W hw
      rwa [e] at this
  · apply perm_range
    · intro y y1 yN
      -- the piece that contains y
      let x := (y - 1) / 49 + 1
      let j := if σ x then (y - 1) % 49 else 48 - (y - 1) % 49
      have hj : j ≤ 48 := by simp only [j]; split <;> omega
      have hu : up σ j x = y := by
        simp only [up, j]
        cases σ x <;> simp <;> omega
      have hx := hc y y1 yN j hu hj
      obtain ⟨p, hpW, hpj⟩ := hall j (by omega)
      rw [List.mem_flatMap]
      refine ⟨p, hpW, ?_⟩
      have hm : y ∈ (if p.1 < t then Po else Pe).map (up σ p.1) := by
        rw [List.mem_map]
        refine ⟨x, ?_, by rw [hpj]; exact hu⟩
        rw [hpj]
        by_cases hjt : j < t
        · rw [if_pos hjt] at hx ⊢
          rw [hPo.mem_iff, List.mem_range'_1]; exact ⟨by omega, by omega⟩
        · rw [if_neg hjt] at hx ⊢
          rw [hPe.mem_iff, List.mem_range'_1]; exact ⟨by omega, by omega⟩
      unfold pc
      cases p.2
      · simpa using hm
      · simpa using hm
    · rw [join_length, hcount, hl, hPo.length_eq, hPe.length_eq, List.length_range',
        List.length_range', hN]

end build

/-- One row of the table of joining patterns. -/
structure Row where
  eps : Nat
  We : List (Nat × Bool)
  Wo : List (Nat × Bool)

/-- Row `t` serves the two values `t`, `t+1`; `We` is for the even one, `Wo` for the odd one. -/
def okRow (t : Nat) (r : Row) : Bool :=
  okP r.eps.testBit (ev t) 2 r.We && okP r.eps.testBit (od t) 3 r.Wo &&
  r.eps.testBit 0 && !r.eps.testBit 1 && r.eps.testBit 2 && (r.eps.testBit t == (t % 2 == 0))

/-- **Induction step.** -/
theorem step (hrow : ∀ t, t ≤ 48 → ∃ r : Row, okRow t r = true)
    {n s : Nat} (hs : s ≤ 48) (h : H n) : H (49 * n + s) := by
  obtain ⟨σ, Po, Pe, ho, he, hPo, hPe, h1, h2, h3, h4⟩ := h
  by_cases hn : n % 2 = 0
  · obtain ⟨r, hr⟩ := hrow s hs
    simp only [okRow, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hr
    obtain ⟨⟨⟨⟨⟨re, ro⟩, e0⟩, e1⟩, e2⟩, et⟩ := hr
    have eo : od n = n + 1 := by unfold od; omega
    have ee : ev n = n := by unfold ev; omega
    rw [eo] at hPo; rw [ee] at hPe
    have s1 : σ (n + 1) = true := by rw [h4]; simp [hn]
    have cov : ∀ t, t ≤ 49 → ∀ y, 1 ≤ y → y ≤ 49 * n + t → ∀ j,
        up σ j ((y - 1) / 49 + 1) = y → j ≤ 48 →
        (y - 1) / 49 + 1 ≤ if j < t then n + 1 else n := by
      intro t ht y y1 y2 j hu hj
      by_cases hjt : j < t
      · rw [if_pos hjt]; omega
      · rw [if_neg hjt]
        by_cases hx : (y - 1) / 49 + 1 = n + 1
        · rw [hx] at hu; simp only [up, s1, if_true] at hu; omega
        · omega
    have cnt : ∀ t, t ≤ 49 → t * (n + 1) + (49 - t) * n = 49 * n + t := by
      intro t ht
      have : t * n + (49 - t) * n = 49 * n := by rw [← Nat.add_mul]; congr 1; omega
      rw [Nat.mul_add]; omega
    have te : ev s ≤ 49 := by unfold ev; omega
    have to : od s ≤ 49 := by unfold od; omega
    obtain ⟨De, we, pe⟩ := build ho he hPo hPe h1 h2 h3 re (cnt _ te) (cov _ te)
    obtain ⟨Do, wo, po⟩ := build ho he hPo hPe h1 h2 h3 ro (cnt _ to) (cov _ to)
    refine ⟨_, Do, De, wo, we, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : od (49 * n + s) = 49 * n + od s := by unfold od; omega
      rw [this]; exact po
    · have : ev (49 * n + s) = 49 * n + ev s := by unfold ev; omega
      rw [this]; exact pe
    · rw [sg_near (j := 0) h1 (by omega)]; exact e0
    · rw [sg_near (j := 1) h1 (by omega)]; exact e1
    · rw [sg_near (j := 2) h1 (by omega)]; exact e2
    · have a1 : (49 * n + s + 1 - 1) / 49 + 1 = n + 1 := by omega
      have a2 : (49 * n + s + 1 - 1) % 49 = s := by omega
      have a3 : (49 * n + s) % 2 = s % 2 := by omega
      simp only [sg, a1, a2, a3, s1, if_true]; exact et
  · obtain ⟨r, hr⟩ := hrow (48 - s) (by omega)
    simp only [okRow, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hr
    obtain ⟨⟨⟨⟨⟨re, ro⟩, e0⟩, e1⟩, e2⟩, et⟩ := hr
    have eo : od n = n := by unfold od; omega
    have ee : ev n = n + 1 := by unfold ev; omega
    rw [eo] at hPo; rw [ee] at hPe
    have s1 : σ (n + 1) = false := by rw [h4]; simp [hn]
    have cov : ∀ t, t ≤ 49 → ∀ y, 1 ≤ y → y ≤ 49 * n + (49 - t) → ∀ j,
        up σ j ((y - 1) / 49 + 1) = y → j ≤ 48 →
        (y - 1) / 49 + 1 ≤ if j < t then n else n + 1 := by
      intro t ht y y1 y2 j hu hj
      by_cases hjt : j < t
      · rw [if_pos hjt]
        by_cases hx : (y - 1) / 49 + 1 = n + 1
        · rw [hx] at hu; simp only [up, s1, Bool.false_eq_true, if_false] at hu; omega
        · omega
      · rw [if_neg hjt]; omega
    have cnt : ∀ t, t ≤ 49 → t * n + (49 - t) * (n + 1) = 49 * n + (49 - t) := by
      intro t ht
      have : t * n + (49 - t) * n = 49 * n := by rw [← Nat.add_mul]; congr 1; omega
      rw [Nat.mul_add]; omega
    have te : ev (48 - s) ≤ 49 := by unfold ev; omega
    have to : od (48 - s) ≤ 49 := by unfold od; omega
    obtain ⟨De, we, pe⟩ := build ho he hPo hPe h1 h2 h3 re (cnt _ te) (cov _ te)
    obtain ⟨Do, wo, po⟩ := build ho he hPo hPe h1 h2 h3 ro (cnt _ to) (cov _ to)
    refine ⟨_, Do, De, wo, we, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : od (49 * n + s) = 49 * n + (49 - od (48 - s)) := by unfold od; omega
      rw [this]; exact po
    · have : ev (49 * n + s) = 49 * n + (49 - ev (48 - s)) := by unfold ev; omega
      rw [this]; exact pe
    · rw [sg_near (j := 0) h1 (by omega)]; exact e0
    · rw [sg_near (j := 1) h1 (by omega)]; exact e1
    · rw [sg_near (j := 2) h1 (by omega)]; exact e2
    · have a1 : (49 * n + s + 1 - 1) / 49 + 1 = n + 1 := by omega
      have a2 : (49 * n + s + 1 - 1) % 49 = s := by omega
      have a3 : (48 - s) % 2 = s % 2 := by omega
      simp only [sg, a1, a2, s1, Bool.false_eq_true, if_false]
      rw [et, a3]
      have : (49 * n + s) % 2 = 1 - s % 2 := by omega
      rw [this]
      rcases Nat.mod_two_eq_zero_or_one s with e | e <;> simp [e]

end K2
