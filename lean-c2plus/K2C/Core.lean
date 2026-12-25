/-
  Orderings of 1..n whose neighbour sums are all of the form k^2+c.
  Part 1: walks, gluing, covering.
  Doubled coordinates as in check.py: the number x of 1..n is written z = 2x - c, so that
  x + x' = k^2 + c  iff  z + z' = 2 k^2.   Only Lean's core library is used.
-/
namespace K2C

/-- `Walk R a b l`: `l` starts at `a`, ends at `b`, and neighbours are related by `R`. -/
inductive Walk {α : Type} (R : α → α → Prop) : α → α → List α → Prop
  | one (a : α) : Walk R a a [a]
  | cons {a b c : α} {l : List α} : R a b → Walk R b c l → Walk R a c (a :: l)

namespace Walk
variable {α β : Type} {R : α → α → Prop} {S : β → β → Prop}

theorem append {a b c d : α} {l m : List α}
    (h : Walk R a b l) (hr : R b c) (h' : Walk R c d m) : Walk R a d (l ++ m) := by
  induction h with
  | one a => exact .cons hr h'
  | cons r _ ih => exact .cons r (ih hr)

theorem reverse (hs : ∀ a b, R a b → R b a) {a b : α}
    {l : List α} (h : Walk R a b l) : Walk R b a l.reverse := by
  induction h with
  | one a => exact .one a
  | cons r _ ih => rw [List.reverse_cons]; exact ih.append (hs _ _ r) (.one _)

theorem map (g : α → β) {a b : α} {l : List α} (h : Walk R a b l)
    (hg : ∀ x y, x ∈ l → y ∈ l → R x y → S (g x) (g y)) :
    Walk S (g a) (g b) (l.map g) := by
  induction h with
  | one a => exact .one _
  | @cons a b c l r h ih =>
    have hb : b ∈ l := by cases h <;> simp
    exact .cons (hg _ _ (by simp) (by simp [hb]) r)
      (ih (fun x y hx hy => hg x y (by simp [hx]) (by simp [hy])))

theorem get {a b : α} {l : List α} (h : Walk R a b l) :
    ∀ i (hi : i + 1 < l.length), R l[i] l[i+1] := by
  induction h with
  | one a => intro i hi; simp at hi
  | @cons a b c l r h ih =>
    intro i hi
    cases i with
    | zero => cases h <;> simpa using r
    | succ i => simpa using ih i (by simpa using hi)

theorem mem_left {a b : α} {l : List α} (h : Walk R a b l) : a ∈ l := by cases h <;> simp
theorem mem_right {a b : α} {l : List α} (h : Walk R a b l) : b ∈ l := by
  induction h with
  | one => simp
  | cons _ _ ih => simp [ih]

end Walk

/-- neighbour relation: the sum is `2 k^2`, and (if `f`) the signs differ -/
def Rel (f : Bool) (σ : Int → Bool) (a b : Int) : Prop :=
  (∃ k : Nat, a + b = 2 * ((k * k : Nat) : Int)) ∧ (f = true → σ a = !σ b)

theorem Rel.symm {f σ} (a b : Int) (h : Rel f σ a b) : Rel f σ b a := by
  obtain ⟨⟨k, hk⟩, hs⟩ := h
  exact ⟨⟨k, by omega⟩, fun e => by rw [hs e]; simp⟩

/-- a duplicate-free list of all elements of `S` that is a walk from `a` to `b` -/
def Path (f : Bool) (σ : Int → Bool) (S : Int → Prop) (a b : Int) : Prop :=
  ∃ l : List Int, l.Nodup ∧ (∀ z, z ∈ l ↔ S z) ∧ Walk (Rel f σ) a b l

theorem Path.congr {f σ S S' a b} (h : Path f σ S a b) (hs : ∀ z, S z ↔ S' z) :
    Path f σ S' a b := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, fun z => (h2 z).trans (hs z), h3⟩

theorem nodup_append' {α : Type} {l m : List α} :
    (l ++ m).Nodup ↔ l.Nodup ∧ m.Nodup ∧ ∀ a ∈ l, ∀ b ∈ m, a ≠ b := List.pairwise_append

/-! ### Gluing -/
section glue
variable {τ κ : Type}

/-- last token -/
def lastT : τ → List τ → τ
  | t, [] => t
  | _, u :: W => lastT u W

/-- `J` holds for all neighbours -/
def chain (J : τ → τ → Bool) : τ → List τ → Bool
  | _, [] => true
  | t, u :: W => J t u && chain J u W

theorem glue_walk {R : Int → Int → Prop} {L : τ → List Int} {i o : τ → Int} {J : τ → τ → Bool} :
    ∀ (W : List τ) (t : τ), chain J t W = true →
    (∀ u ∈ t :: W, ∀ v ∈ t :: W, J u v = true → R (o u) (i v)) →
    (∀ u ∈ t :: W, Walk R (i u) (o u) (L u)) →
    Walk R (i t) (o (lastT t W)) ((t :: W).flatMap L)
  | [], t, _, _, hw => by simpa [lastT] using hw t (by simp)
  | u :: W, t, hc, hJ, hw => by
    simp only [chain, Bool.and_eq_true] at hc
    rw [List.flatMap_cons]
    refine (hw t (by simp)).append (hJ t (by simp) u (by simp) hc.1) ?_
    exact glue_walk W u hc.2 (fun a ha b hb => hJ a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb)) (fun a ha => hw a (List.mem_cons_of_mem _ ha))

theorem glue_nodup {L : τ → List Int} (key : τ → κ) (ky : Int → κ) :
    ∀ W : List τ, (W.map key).Nodup → (∀ t ∈ W, (L t).Nodup) →
    (∀ t ∈ W, ∀ y ∈ L t, ky y = key t) → (W.flatMap L).Nodup
  | [], _, _, _ => by simp
  | t :: W, h1, h2, h3 => by
    rw [List.map_cons, List.nodup_cons] at h1
    rw [List.flatMap_cons, nodup_append']
    refine ⟨h2 t (by simp), glue_nodup key ky W h1.2 (fun u hu => h2 u (by simp [hu]))
      (fun u hu => h3 u (by simp [hu])), ?_⟩
    intro y hy z hz e
    subst e
    rw [List.mem_flatMap] at hz
    obtain ⟨u, hu, hyu⟩ := hz
    refine h1.1 (List.mem_map.2 ⟨u, hu, ?_⟩)
    rw [← h3 u (by simp [hu]) y hyu, h3 t (by simp) y hy]

end glue

/-! ### Covering checks with bit masks -/

theorem perm_of_cover {α : Type} [BEq α] [LawfulBEq α] : ∀ (s l : List α), s.Nodup →
    (∀ x ∈ s, x ∈ l) → l.length ≤ s.length → l.Perm s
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

/-- bit mask of `a, a+1, .., a+n-1` -/
def rm (a n : Nat) : Nat := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 n) 1) a

theorem rm_bit (a n i : Nat) : (rm a n).testBit i = true ↔ a ≤ i ∧ i < a + n := by
  have : rm a n = (2 ^ n - 1) <<< a := by
    show (1 <<< n - 1) <<< a = _
    rw [Nat.one_shiftLeft]
  rw [this, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp; omega

def In3 (a1 n1 a2 n2 a3 n3 i : Nat) : Prop :=
  (a1 ≤ i ∧ i < a1 + n1) ∨ (a2 ≤ i ∧ i < a2 + n2) ∨ (a3 ≤ i ∧ i < a3 + n3)

def rm3 (a1 n1 a2 n2 a3 n3 : Nat) : Nat := Nat.lor (Nat.lor (rm a1 n1) (rm a2 n2)) (rm a3 n3)

theorem rm3_bit {a1 n1 a2 n2 a3 n3 i : Nat} :
    (rm3 a1 n1 a2 n2 a3 n3).testBit i = true ↔ In3 a1 n1 a2 n2 a3 n3 i := by
  show ((rm a1 n1 ||| rm a2 n2) ||| rm a3 n3).testBit i = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, rm_bit, rm_bit, rm_bit,
    or_assoc]; rfl

theorem cov3 {l : List Nat} {M a1 n1 a2 n2 a3 n3 : Nat} (hm : ∀ i, M.testBit i = true → i ∈ l)
    (hM : M = rm3 a1 n1 a2 n2 a3 n3) (hl : l.length = n1 + n2 + n3)
    (h1 : a1 + n1 ≤ a2) (h2 : a2 + n2 ≤ a3) :
    l.Nodup ∧ ∀ i, i ∈ l ↔ In3 a1 n1 a2 n2 a3 n3 i := by
  let C := List.range' a1 n1 ++ (List.range' a2 n2 ++ List.range' a3 n3)
  have mC : ∀ i, i ∈ C ↔ In3 a1 n1 a2 n2 a3 n3 i := by
    intro i; simp only [C, List.mem_append, List.mem_range'_1, In3]
  have nC : C.Nodup := by
    simp only [C]
    rw [nodup_append', nodup_append']
    refine ⟨List.nodup_range' 1, ⟨List.nodup_range' 1, List.nodup_range' 1, ?_⟩, ?_⟩
    · intro x hx y hy; rw [List.mem_range'_1] at hx hy; omega
    · intro x hx y hy; rw [List.mem_append, List.mem_range'_1, List.mem_range'_1] at hy
      rw [List.mem_range'_1] at hx; omega
  have p : l.Perm C := perm_of_cover C l nC
    (fun x hx => hm x (by rw [hM, rm3_bit]; exact (mC x).1 hx)) (by simp [C, hl]; omega)
  exact ⟨p.nodup_iff.2 nC, fun i => p.mem_iff.trans (mC i)⟩

/-- is `s = 2 k^2` for some `k < 40`? -/
def sqMaskLit : Nat := 0x40000000000000000000000000000000000000100000000000000000000000000000000000004000000000000000000000000000000000001000000000000000000000000000000000004000000000000000000000000000000000100000000000000000000000000000000040000000000000000000000000000000100000000000000000000000000000004000000000000000000000000000001000000000000000000000000000004000000000000000000000000000100000000000000000000000000040000000000000000000000000100000000000000000000000004000000000000000000000001000000000000000000000004000000000000000000000100000000000000000000040000000000000000000100000000000000000004000000000000000001000000000000000004000000000000000100000000000000040000000000000100000000000004000000000001000000000004000000000100000000040000000100000004000001000004000100040105

def isSq (s : Int) : Bool := match s with
  | .ofNat n => Nat.testBit sqMaskLit n
  | .negSucc _ => false

theorem sq_table : ((List.range 3100).all fun n => !Nat.testBit sqMaskLit n ||
    (List.range 40).any fun k => n == 2 * (k * k)) = true := by decide +kernel

set_option exponentiation.threshold 4000 in
theorem isSq_spec {s : Int} (h : isSq s = true) : ∃ k : Nat, s = 2 * ((k * k : Nat) : Int) := by
  unfold isSq at h
  split at h
  · rename_i n
    have hn : n < 3100 := by
      rcases Nat.lt_or_ge n 3100 with g | g
      · exact g
      · have : sqMaskLit < 2 ^ n :=
          Nat.lt_of_lt_of_le (by decide +kernel : sqMaskLit < 2 ^ 3100)
            (Nat.pow_le_pow_right (by omega) g)
        rw [Nat.testBit_lt_two_pow this] at h; simp at h
    have := List.all_eq_true.1 sq_table n (List.mem_range.2 hn)
    rw [h] at this
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at this
    obtain ⟨k, _, e⟩ := this
    exact ⟨k, by rw [e]; simp⟩
  · simp at h

end K2C
