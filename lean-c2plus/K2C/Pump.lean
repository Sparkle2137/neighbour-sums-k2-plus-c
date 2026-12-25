import K2C.Step
/-
  Part 5: the pumping lemma.  From one path on `[-A,B]` with "strands" of period `P`
  one gets paths on `[-A-2PT, B+2PT]` for all `T ≥ 1`.
-/
namespace K2C

/-- `[-A, B]` without `[-ex, ex]` (`ex = -1`: nothing removed) -/
def SE (par ex A B z : Int) : Prop := -A ≤ z ∧ z ≤ B ∧ z % 2 = par ∧ (z < -ex ∨ ex < z)

/-- class of a number: side and residue of the height modulo the period -/
def cl (P : Nat) (z : Int) : Nat := (if 0 < z then P else 0) + z.natAbs / 2 % P
/-- shift outwards by `q` -/
def so (q z : Int) : Int := if 0 < z then z + q else z - q

theorem cl_lt {P : Nat} (hP : 1 ≤ P) (z : Int) : cl P z < 2 * P := by
  have := Nat.mod_lt (z.natAbs / 2) hP
  unfold cl; split <;> omega

theorem so_pos {q z : Int} (hq : 0 ≤ q) : 0 < so q z ↔ 0 < z := by unfold so; split <;> omega

theorem so_abs {q z : Int} (hq : 0 ≤ q) : ((so q z).natAbs : Int) = z.natAbs + q := by
  unfold so; split <;> omega

theorem cl_so (P k : Nat) (z : Int) : cl P (so ((2 * P * k : Nat) : Int) z) = cl P z := by
  have h1 := so_abs (z := z) (q := ((2 * P * k : Nat) : Int)) (by omega)
  have h2 := so_pos (z := z) (q := ((2 * P * k : Nat) : Int)) (by omega)
  have h3 : (so ((2 * P * k : Nat) : Int) z).natAbs / 2 = z.natAbs / 2 + P * k := by
    rw [Nat.mul_assoc] at h1 ⊢; omega
  unfold cl
  rw [h3, Nat.add_mul_mod_self_left]
  by_cases h : 0 < z
  · rw [if_pos h, if_pos (h2.2 h)]
  · rw [if_neg h, if_neg (mt h2.1 h)]

/-- numbers of the same class and parity differ by a multiple of the period -/
theorem cl_eq {P : Nat} {x y : Int} (h : cl P x = cl P y) (hP : 1 ≤ P)
    (hpar : x % 2 = y % 2) (hle : x.natAbs ≤ y.natAbs) :
    (0 < x ↔ 0 < y) ∧ ∃ k : Nat, y.natAbs = x.natAbs + 2 * P * k := by
  have hx := Nat.mod_lt (x.natAbs / 2) hP
  have hy := Nat.mod_lt (y.natAbs / 2) hP
  have a : (0 < x ↔ 0 < y) ∧ x.natAbs / 2 % P = y.natAbs / 2 % P := by
    unfold cl at h
    split at h <;> split at h <;> refine ⟨?_, ?_⟩ <;> omega
  refine ⟨a.1, ?_⟩
  have := Nat.sub_mod_eq_zero_of_mod_eq a.2.symm
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero this
  refine ⟨k, ?_⟩
  rw [Nat.mul_assoc]; omega

inductive PTok
  | e (z : Int)
  | b (i : Nat) (rev : Bool)

def keyP : PTok → Bool × Int
  | .e z => (true, z)
  | .b i _ => (false, i)

/-- data of one pumped path -/
structure PD where
  P : Nat
  h : Nat
  nR : Nat
  th : Nat → Nat
  sid : Nat → Nat
  R : Nat → List Int
  hd : Nat → Int
  tl : Nat → Int
  per : Nat → Bool
  low : Int → Bool

namespace PD
variable (D : PD)

/-- the sign function; it does not depend on `T` -/
def sg (z : Int) : Bool := if z.natAbs ≤ D.h then D.low z else D.per (cl D.P z)

/-- symbolic value: `(v, τ, s)` stands for the number `v + τ·2PT` with sign `s` -/
def ev (z : Int) : Int × Int × Bool :=
  if z.natAbs < D.th (cl D.P z) then (z, 0, D.sg z)
  else (z, if 0 < z then 1 else -1, D.per (cl D.P z))
def bi (i : Nat) : Int × Int × Bool := (D.hd i - 2 * D.P, 1, D.per (cl D.P (D.hd i)))
def bo (i : Nat) : Int × Int × Bool := (D.tl i, 0, D.per (cl D.P (D.tl i)))
def pin : PTok → Int × Int × Bool | .e z => D.ev z | .b i false => D.bi i | .b i true => D.bo i
def pout : PTok → Int × Int × Bool | .e z => D.ev z | .b i false => D.bo i | .b i true => D.bi i
def J (t u : PTok) : Bool :=
  isSq ((D.pout t).1 + (D.pin u).1) && ((D.pout t).2.1 + (D.pin u).2.1 == 0) &&
  ((D.pout t).2.2 != (D.pin u).2.2)

/-- neighbours in a strand -/
def RS (x y : Int) : Prop := (0 < x ↔ ¬ 0 < y) ∧ (∃ k : Nat, x + y = 2 * ((k * k : Nat) : Int)) ∧
  D.per (cl D.P x) = !D.per (cl D.P y)

structure Good (par ex A B : Int) : Prop where
  hP : 1 ≤ D.P
  hA : 0 ≤ A
  hB : 0 ≤ B
  hex : ex ≤ D.h
  hth : ∀ c, c < 2 * D.P → D.h < D.th c
  mem : ∀ i, i < D.nR → ∀ x ∈ D.R i, x.natAbs = D.th (cl D.P x) ∧ D.sid (cl D.P x) = i ∧
    SE par ex A B x
  all : ∀ c, c < 2 * D.P → D.sid c < D.nR ∧ ∃ x ∈ D.R (D.sid c), cl D.P x = c
  nod : ∀ i, i < D.nR → (D.R i).Nodup
  wlk : ∀ i, i < D.nR → Walk D.RS (D.hd i) (D.tl i) (D.R i)
  hdp : ∀ i, i < D.nR → 0 < D.hd i
  tlp : ∀ i, i < D.nR → ¬ 0 < D.tl i
  foot : ∀ i, i < D.nR → ∃ k : Nat, D.tl i + (D.hd i - 2 * D.P) = 2 * ((k * k : Nat) : Int)
  fs : ∀ i, i < D.nR → D.per (cl D.P (D.tl i)) = !D.per (cl D.P (D.hd i))

/-- the copies `T-1, .., 0` of strand `i` -/
def block (i : Nat) : Nat → List Int
  | 0 => []
  | T + 1 => (D.R i).map (so ((2 * D.P * T : Nat) : Int)) ++ block i T

/-- the list of a token -/
def Lt (T : Nat) : PTok → List Int
  | .e z => if z.natAbs < D.th (cl D.P z) then [z] else [so ((2 * D.P * T : Nat) : Int) z]
  | .b i false => D.block i T
  | .b i true => (D.block i T).reverse

theorem Lt_e (T : Nat) (z : Int) : D.Lt T (.e z) =
    if z.natAbs < D.th (cl D.P z) then [z] else [so ((2 * D.P * T : Nat) : Int) z] := rfl

def val (T : Nat) (a : Int × Int × Bool) : Int := a.1 + a.2.1 * ((2 * D.P * T : Nat) : Int)

variable {D} {par ex A B : Int}

theorem mem_block {i : Nat} {Y : Int} : ∀ T, Y ∈ D.block i T ↔
    ∃ k, k < T ∧ ∃ x ∈ D.R i, Y = so ((2 * D.P * k : Nat) : Int) x
  | 0 => by simp [block]
  | T + 1 => by
    rw [block, List.mem_append, mem_block T, List.mem_map]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨k, hk, x, hx, rfl⟩)
      · exact ⟨T, by omega, x, hx, rfl⟩
      · exact ⟨k, by omega, x, hx, rfl⟩
    · rintro ⟨k, hk, x, hx, rfl⟩
      by_cases h : k = T
      · subst h; exact .inl ⟨x, hx, rfl⟩
      · exact .inr ⟨k, by omega, x, hx, rfl⟩

theorem same (hg : D.Good par ex A B) {i : Nat} (hi : i < D.nR) {x y : Int} (hx : x ∈ D.R i)
    (hy : y ∈ D.R i) (h : cl D.P x = cl D.P y) : x = y := by
  have a := (hg.mem i hi x hx).1
  have b := (hg.mem i hi y hy).1
  rw [h, ← b] at a
  have c1 := (hg.mem i hi x hx).2.2.2.2.1
  have c2 := (hg.mem i hi y hy).2.2.2.2.1
  have := (cl_eq h hg.hP (by omega) (by omega)).1
  omega

theorem so_inj {q x y : Int} (hq : 0 ≤ q) (h : so q x = so q y) : x = y := by
  unfold so at h; split at h <;> split at h <;> omega

theorem block_nodup (hg : D.Good par ex A B) {i : Nat} (hi : i < D.nR) : ∀ T, (D.block i T).Nodup
  | 0 => by simp [block]
  | T + 1 => by
    rw [block, nodup_append']
    refine ⟨?_, block_nodup hg hi T, ?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (so_inj (by omega) e)) (hg.nod i hi)
    · intro a ha b hb e
      subst e
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨k, hk, y, hy, e⟩ := (mem_block T).1 hb
      have c := congrArg (cl D.P) e
      rw [cl_so, cl_so] at c
      have := same hg hi hx hy c
      subst this
      have e' := congrArg (fun z : Int => (z.natAbs : Int)) e
      simp only [so_abs (Int.ofNat_nonneg _)] at e'
      have h1 : 2 * D.P * T = 2 * D.P * k := by omega
      have := Nat.eq_of_mul_eq_mul_left (by have := hg.hP; omega) h1
      omega

/-- heights above `h` have the periodic sign -/
theorem sg_high {z : Int} (h : D.h < z.natAbs) : D.sg z = D.per (cl D.P z) := by
  unfold sg; rw [if_neg (by omega)]

theorem strand_high (hg : D.Good par ex A B) {i : Nat} (hi : i < D.nR) {x : Int} (hx : x ∈ D.R i)
    (k : Nat) : D.sg (so ((2 * D.P * k : Nat) : Int) x) = D.per (cl D.P x) := by
  have a := (hg.mem i hi x hx).1
  have b := hg.hth _ (cl_lt hg.hP x)
  have c := so_abs (z := x) (q := ((2 * D.P * k : Nat) : Int)) (by omega)
  rw [sg_high (by omega), cl_so]

theorem copy_walk (hg : D.Good par ex A B) {i : Nat} (hi : i < D.nR) (k : Nat) :
    Walk (Rel true D.sg) (so ((2 * D.P * k : Nat) : Int) (D.hd i)) (so ((2 * D.P * k : Nat) : Int) (D.tl i))
      ((D.R i).map (so ((2 * D.P * k : Nat) : Int))) := by
  refine (hg.wlk i hi).map _ ?_
  rintro x y hx hy ⟨h1, ⟨m, hm⟩, h3⟩
  refine ⟨⟨m, ?_⟩, fun _ => ?_⟩
  · rw [← hm]; unfold so; split <;> split <;> omega
  · rw [strand_high hg hi hx, strand_high hg hi hy, h3]

theorem block_walk (hg : D.Good par ex A B) {i : Nat} (hi : i < D.nR) : ∀ T,
    Walk (Rel true D.sg) (so ((2 * D.P * T : Nat) : Int) (D.hd i)) (D.tl i) (D.block i (T + 1))
  | 0 => by
    have := copy_walk hg hi 0
    have e : so ((2 * D.P * 0 : Nat) : Int) (D.tl i) = D.tl i := by unfold so; simp
    rw [e] at this
    simpa [block] using this
  | T + 1 => by
    rw [block]
    refine (copy_walk hg hi (T + 1)).append ?_ (block_walk hg hi T)
    refine ⟨?_, fun _ => ?_⟩
    · obtain ⟨m, hm⟩ := hg.foot i hi
      refine ⟨m, ?_⟩
      rw [← hm]
      have a := hg.hdp i hi
      have b := hg.tlp i hi
      have e : 2 * D.P * (T + 1) = 2 * D.P * T + 2 * D.P := by rw [Nat.mul_add, Nat.mul_one]
      rw [e]
      unfold so; rw [if_pos a, if_neg b]; omega
    · rw [strand_high hg hi (hg.wlk i hi).mem_right, strand_high hg hi (hg.wlk i hi).mem_left]
      exact hg.fs i hi

/-- **Pumping lemma.** -/
theorem pump (hg : D.Good par ex A B) {t : PTok} {W : List PTok}
    (hc : chain D.J t W = true) (hk : ((t :: W).map keyP).Nodup)
    (he : ∀ z, (true, z) ∈ (t :: W).map keyP ↔ SE par ex A B z)
    (hb : ∀ i : Nat, (false, (i : Int)) ∈ (t :: W).map keyP ↔ i < D.nR)
    (T : Nat) (hT : 1 ≤ T) :
    Path true D.sg (SE par ex (A + ((2 * D.P * T : Nat) : Int)) (B + ((2 * D.P * T : Nat) : Int)))
      (D.val T (D.pin t)) (D.val T (D.pout (lastT t W))) := by
  have hbb : ∀ i r, PTok.b i r ∈ t :: W → i < D.nR := fun i r h =>
    (hb i).1 (List.mem_map.2 ⟨_, h, rfl⟩)
  have hee : ∀ z, PTok.e z ∈ t :: W → SE par ex A B z := fun z h =>
    (he z).1 (List.mem_map.2 ⟨_, h, rfl⟩)
  -- values and walks of tokens
  have vev : ∀ z, D.val T (D.ev z) = if z.natAbs < D.th (cl D.P z) then z
      else so ((2 * D.P * T : Nat) : Int) z := by
    intro z; unfold val ev so
    by_cases h : z.natAbs < D.th (cl D.P z)
    · rw [if_pos h, if_pos h]; simp
    · rw [if_neg h, if_neg h]
      by_cases h0 : 0 < z
      · simp only [if_pos h0]; omega
      · simp only [if_neg h0]; omega
  have hw0 : ∀ i, i < D.nR →
      Walk (Rel true D.sg) (D.val T (D.bi i)) (D.val T (D.bo i)) (D.block i T) := by
    intro i hi
    obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    have := block_walk hg hi T
    have e1 : D.val (T + 1) (D.bi i) = so ((2 * D.P * T : Nat) : Int) (D.hd i) := by
      have e : 2 * D.P * (T + 1) = 2 * D.P * T + 2 * D.P := by rw [Nat.mul_add, Nat.mul_one]
      unfold val bi so; rw [if_pos (hg.hdp i hi), e]; simp only; omega
    have e2 : D.val (T + 1) (D.bo i) = D.tl i := by unfold val bo; simp
    rw [e1, e2]; exact this
  have hw : ∀ u ∈ t :: W,
      Walk (Rel true D.sg) (D.val T (D.pin u)) (D.val T (D.pout u)) (D.Lt T u) := by
    intro u hu
    match u, hu with
    | .e z, _ =>
      show Walk _ (D.val T (D.ev z)) (D.val T (D.ev z)) _
      rw [vev, Lt_e]; split <;> exact .one _
    | .b i false, hu => exact hw0 i (hbb i _ hu)
    | .b i true, hu => exact (hw0 i (hbb i _ hu)).reverse Rel.symm
  -- signs of the ends of tokens
  have sev : ∀ z, D.sg (D.val T (D.ev z)) = (D.ev z).2.2 := by
    intro z
    rw [vev]; unfold ev
    by_cases h : z.natAbs < D.th (cl D.P z)
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      have b := hg.hth _ (cl_lt hg.hP z)
      have c := so_abs (z := z) (q := ((2 * D.P * T : Nat) : Int)) (by omega)
      rw [sg_high (by omega), cl_so]
  have sbi : ∀ i, i < D.nR → D.sg (D.val T (D.bi i)) = (D.bi i).2.2 := by
    intro i hi
    obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    have e1 : D.val (T + 1) (D.bi i) = so ((2 * D.P * T : Nat) : Int) (D.hd i) := by
      have e : 2 * D.P * (T + 1) = 2 * D.P * T + 2 * D.P := by rw [Nat.mul_add, Nat.mul_one]
      unfold val bi so; rw [if_pos (hg.hdp i hi), e]; simp only; omega
    rw [e1, strand_high hg hi (hg.wlk i hi).mem_left]; rfl
  have sbo : ∀ i, i < D.nR → D.sg (D.val T (D.bo i)) = (D.bo i).2.2 := by
    intro i hi
    have e2 : D.val T (D.bo i) = so ((2 * D.P * 0 : Nat) : Int) (D.tl i) := by
      unfold val bo so; simp
    rw [e2, strand_high hg hi (hg.wlk i hi).mem_right]; rfl
  have sin : ∀ u ∈ t :: W, D.sg (D.val T (D.pin u)) = (D.pin u).2.2 := by
    intro u hu
    match u, hu with
    | .e z, _ => exact sev z
    | .b i false, hu => exact sbi i (hbb i _ hu)
    | .b i true, hu => exact sbo i (hbb i _ hu)
  have sout : ∀ u ∈ t :: W, D.sg (D.val T (D.pout u)) = (D.pout u).2.2 := by
    intro u hu
    match u, hu with
    | .e z, _ => exact sev z
    | .b i false, hu => exact sbo i (hbb i _ hu)
    | .b i true, hu => exact sbi i (hbb i _ hu)
  have ndup : ∀ u ∈ t :: W, (D.Lt T u).Nodup := by
    intro u hu
    match u, hu with
    | .e z, _ => rw [Lt_e]; split <;> simp
    | .b i false, hu => exact block_nodup hg (hbb i _ hu) T
    | .b i true, hu => exact List.pairwise_reverse.2 ((block_nodup hg (hbb i _ hu) T).imp Ne.symm)
  -- the token of a number
  let q : Int := ((2 * D.P * T : Nat) : Int)
  let ky : Int → Bool × Int := fun Y =>
    if Y.natAbs < D.th (cl D.P Y) then (true, Y)
    else if (Y.natAbs : Int) < D.th (cl D.P Y) + q then (false, (D.sid (cl D.P Y) : Int))
    else (true, if 0 < Y then Y - q else Y + q)
  have kb : ∀ i, i < D.nR → ∀ Y ∈ D.block i T, ky Y = (false, (i : Int)) := by
    intro i hi Y hY
    obtain ⟨k, hk, x, hx, rfl⟩ := (mem_block T).1 hY
    obtain ⟨a, b, _⟩ := hg.mem i hi x hx
    have c := so_abs (z := x) (q := ((2 * D.P * k : Nat) : Int)) (by omega)
    have d : 2 * D.P * k < 2 * D.P * T := Nat.mul_lt_mul_of_pos_left hk (by have := hg.hP; omega)
    simp only [ky, q]
    rw [cl_so, if_neg (by omega), if_pos (by omega), b]
  have hky : ∀ u ∈ t :: W, ∀ Y ∈ D.Lt T u, ky Y = keyP u := by
    intro u hu Y hY
    match u, hu with
    | .e z, hu =>
      rw [Lt_e] at hY
      by_cases h : z.natAbs < D.th (cl D.P z)
      · rw [if_pos h, List.mem_singleton] at hY; subst hY
        simp only [ky, if_pos h, keyP]
      · rw [if_neg h, List.mem_singleton] at hY; subst hY
        have c := so_abs (z := z) (q := ((2 * D.P * T : Nat) : Int)) (by omega)
        have d := so_pos (z := z) (q := ((2 * D.P * T : Nat) : Int)) (by omega)
        simp only [ky, q]
        rw [cl_so, if_neg (by omega), if_neg (by omega)]
        simp only [keyP, Prod.mk.injEq, true_and]
        by_cases hz : 0 < z
        · rw [if_pos (d.2 hz)]; unfold so; rw [if_pos hz]; omega
        · rw [if_neg (mt d.1 hz)]; unfold so; rw [if_neg hz]; omega
    | .b i false, hu => exact kb i (hbb i _ hu) Y hY
    | .b i true, hu => exact kb i (hbb i _ hu) Y (List.mem_reverse.1 hY)
  refine ⟨(t :: W).flatMap (D.Lt T), glue_nodup keyP ky _ hk ndup hky, ?_, ?_⟩
  · intro Y
    rw [List.mem_flatMap]
    have hex := hg.hex
    have hth := hg.hth _ (cl_lt hg.hP Y)
    constructor
    · rintro ⟨u, hu, hY⟩
      have blk : ∀ i, i < D.nR → Y ∈ D.block i T →
          SE par ex (A + ((2 * D.P * T : Nat) : Int)) (B + ((2 * D.P * T : Nat) : Int)) Y := by
        intro i hi hY
        obtain ⟨k, hk, x, hx, rfl⟩ := (mem_block T).1 hY
        obtain ⟨a, _, s1, s2, s3, s4⟩ := hg.mem i hi x hx
        rw [cl_so] at hth
        have d : 2 * D.P * k < 2 * D.P * T := Nat.mul_lt_mul_of_pos_left hk (by have := hg.hP; omega)
        have d1 : 2 * D.P * k = 2 * (D.P * k) := Nat.mul_assoc _ _ _
        unfold SE so
        split <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      match u, hu with
      | .e z, hu =>
        obtain ⟨s1, s2, s3, s4⟩ := hee z hu
        rw [Lt_e] at hY
        have d1 : 2 * D.P * T = 2 * (D.P * T) := Nat.mul_assoc _ _ _
        by_cases h : z.natAbs < D.th (cl D.P z)
        · rw [if_pos h, List.mem_singleton] at hY; subst hY
          exact ⟨by omega, by omega, s3, s4⟩
        · rw [if_neg h, List.mem_singleton] at hY; subst hY
          unfold SE so
          split <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      | .b i false, hu => exact blk i (hbb i _ hu) hY
      | .b i true, hu => exact blk i (hbb i _ hu) (List.mem_reverse.1 hY)
    · rintro ⟨s1, s2, s3, s4⟩
      obtain ⟨hi, x, hx, hcx⟩ := hg.all _ (cl_lt hg.hP Y)
      obtain ⟨x1, _, x2, x3, x4, x5⟩ := hg.mem _ hi x hx
      rw [hcx] at x1
      have d1 : 2 * D.P * T = 2 * (D.P * T) := Nat.mul_assoc _ _ _
      by_cases h1 : Y.natAbs < D.th (cl D.P Y)
      · have side := (cl_eq hcx.symm hg.hP (by omega) (by omega)).1
        have r : -A ≤ Y ∧ Y ≤ B := by
          have := hg.hA; have := hg.hB
          by_cases p : 0 < Y
          · have := side.1 p; omega
          · have := mt side.2 p; omega
        obtain ⟨u, hu, e⟩ := List.mem_map.1 ((he Y).2 ⟨r.1, r.2, s3, s4⟩)
        refine ⟨u, hu, ?_⟩
        match u, e with
        | .e z, e =>
          simp only [keyP, Prod.mk.injEq, true_and] at e; subst e
          rw [Lt_e, if_pos h1]; simp
      · obtain ⟨side, k, hk⟩ := cl_eq hcx hg.hP (by omega) (by omega)
        by_cases h2 : k < T
        · obtain ⟨u, hu, e⟩ := List.mem_map.1 ((hb _).2 hi)
          refine ⟨u, hu, ?_⟩
          have : Y ∈ D.block (D.sid (cl D.P Y)) T := by
            refine (mem_block T).2 ⟨k, h2, x, hx, ?_⟩
            unfold so; split <;> omega
          match u, e with
          | .b i false, e =>
            simp only [keyP, Prod.mk.injEq, true_and] at e
            have e : i = D.sid (cl D.P Y) := by omega
            subst e; exact this
          | .b i true, e =>
            simp only [keyP, Prod.mk.injEq, true_and] at e
            have e : i = D.sid (cl D.P Y) := by omega
            subst e; exact List.mem_reverse.2 this
        · obtain ⟨k', rfl⟩ : ∃ k', k = T + k' := ⟨k - T, by omega⟩
          have d2 : 2 * D.P * (T + k') = 2 * D.P * T + 2 * D.P * k' := Nat.mul_add _ _ _
          let z : Int := if 0 < Y then Y - ((2 * D.P * T : Nat) : Int) else Y + ((2 * D.P * T : Nat) : Int)
          have hzY : so ((2 * D.P * T : Nat) : Int) z = Y := by
            simp only [z]; unfold so; split <;> split <;> omega
          have hcz : cl D.P z = cl D.P Y := by rw [← hzY, cl_so]
          have hzS : SE par ex A B z := by
            simp only [z]; split <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
          have hza : D.th (cl D.P Y) ≤ z.natAbs := by
            simp only [z]; split <;> omega
          obtain ⟨u, hu, e⟩ := List.mem_map.1 ((he z).2 hzS)
          refine ⟨u, hu, ?_⟩
          match u, e with
          | .e z', e =>
            simp only [keyP, Prod.mk.injEq, true_and] at e; subst e
            rw [Lt_e, hcz, if_neg (by omega), hzY]; simp
  · refine glue_walk (J := D.J) W t hc ?_ hw
    intro u hu v hv h
    simp only [J, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨?_, fun _ => ?_⟩
    · obtain ⟨k, hk⟩ := isSq_spec h1
      refine ⟨k, ?_⟩
      rw [← hk]; unfold val
      have : (D.pout u).2.1 = -(D.pin v).2.1 := by omega
      rw [this, Int.neg_mul]; omega
    · rw [sout u hu, sin v hv]
      revert h3; cases (D.pout u).2.2 <;> cases (D.pin v).2.2 <;> simp

end PD
end K2C
