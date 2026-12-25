import K2C.Blow
/-
  Part 3: the hypotheses `H` and `G`, and the steps
    H(a,b) → H(9a+4+s, 9b+4+t),   G(b) → G(9b+4+s),   G(b) → H(a, 9b+4+s)
  (all numbers doubled).
-/
namespace K2C

def b2 (i : Bool) : Int := if i then 2 else 0

/-- `[-A, B]` without the core -/
def SH (par A B z : Int) : Prop :=
  -A ≤ z ∧ z ≤ B ∧ z % 2 = par ∧ (z < -(2 + par) ∨ 2 + par < z)

/-- ends (with signs): `0` even, `1` odd with sum `+1`, `2` odd with sum `-1` -/
def tend (par : Int) : Nat → End × End
  | 0 => ((4 + par, true), (10 + par, false))
  | 1 => ((4 + par, true), (6 + 3 * par, true))
  | _ => ((10 + par, false), (8 - par, false))

/-- the four sign cases: type of the path on `[-A-2i, B+2j]` -/
def cty : Nat → Bool → Bool → Nat
  | 0, false, false => 0 | 0, true, false => 1 | 0, false, true => 2 | 0, true, true => 0
  | 1, false, false => 0 | 1, true, false => 2 | 1, false, true => 1 | 1, true, true => 0
  | 2, false, false => 1 | 2, true, false => 0 | 2, false, true => 0 | 2, true, true => 2
  | _, false, false => 2 | _, true, false => 0 | _, false, true => 0 | _, true, true => 1
/-- sign of `-A-2` -/
def csm : Nat → Bool | 0 => true | 1 => false | 2 => false | _ => true
/-- sign of `B+2` -/
def csp : Nat → Bool | 0 => false | 1 => true | 2 => false | _ => true

def Sgn (par : Int) (σ : Int → Bool) : Prop :=
  σ (4 + par) = true ∧ σ (6 + 3 * par) = true ∧ σ (10 + par) = false ∧ σ (8 - par) = false

/-- the induction hypothesis -/
def H (par A B : Int) : Prop := ∃ (σ : Int → Bool) (c : Nat), Sgn par σ ∧
  σ (-A - 2) = csm c ∧ σ (B + 2) = csp c ∧
  ∀ i j : Bool, Path true σ (SH par (A + b2 i) (B + b2 j))
    (tend par (cty c i j)).1.1 (tend par (cty c i j)).2.1

theorem tend_sgn {par : Int} {σ : Int → Bool} (h : Sgn par σ) (e : Nat) :
    σ (tend par e).1.1 = (tend par e).1.2 ∧ σ (tend par e).2.1 = (tend par e).2.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  match e with
  | 0 => exact ⟨h1, h3⟩
  | 1 => exact ⟨h1, h2⟩
  | _ + 2 => exact ⟨h3, h4⟩

/-- `(g, B]` -/
def SG (par B z : Int) : Prop := 6 + par < z ∧ z ≤ B ∧ z % 2 = par
def tG (par : Int) (odd : Bool) : End × End :=
  if odd then ((8 + par, true), (10 + 5 * par, true)) else ((8 + par, true), (12 + par, false))
def SgnG (par : Int) (σ : Int → Bool) : Prop :=
  σ (8 + par) = true ∧ σ (12 + par) = false ∧ σ (10 + 5 * par) = true
/-- one-sided hypothesis; `c`: the first set has an even number of elements -/
def G (par B : Int) : Prop := ∃ (σ : Int → Bool) (c : Bool), SgnG par σ ∧ σ (B + 2) = c ∧
  ∀ j : Bool, Path true σ (SG par (B + b2 j)) (tG par (c == j)).1.1 (tG par (c == j)).2.1

theorem tG_sgn {par : Int} {σ : Int → Bool} (h : SgnG par σ) (e : Bool) :
    σ (tG par e).1.1 = (tG par e).1.2 ∧ σ (tG par e).2.1 = (tG par e).2.2 := by
  obtain ⟨h1, h2, h3⟩ := h
  cases e
  · exact ⟨h1, h2⟩
  · exact ⟨h1, h3⟩

def sgv (b : Bool) (r : Int) : Int := if b then r else -r
def sgnOut (ε : Int → Bool) (b : Bool) (u : Int) : Bool := if b then ε u else !ε (-u)

structure Row where
  em : Nat
  sm : Nat
  c : Nat
  p00 : Nat
  p10 : Nat
  p01 : Nat
  p11 : Nat

def Row.p (R : Row) : Bool → Bool → Nat
  | false, false => R.p00 | true, false => R.p10 | false, true => R.p01 | true, true => R.p11
def Row.ε (R : Row) (r : Int) : Bool := Nat.testBit R.em (r + 4).toNat
def Row.sg (R : Row) (z : Int) : Bool := Nat.testBit R.sm (z + 44).toNat

def okSgn (par : Int) (sg : Int → Bool) : Bool :=
  sg (4 + par) && sg (6 + 3 * par) && !sg (10 + par) && !sg (8 - par)

/-- does piece `r` contain `-a-2`, `b+2`? -/
def al (c : Nat) (s : Int) (r : Int) : Bool := decide (5 - s ≤ sgv (csm c) r)
def be (b : Bool) (t : Int) (r : Int) : Bool := decide (sgv b r ≤ t - 5)
def EH (par : Int) (c : Nat) (s t : Int) (r : Int) : End × End :=
  tend par (cty c (al c s r) (be (csp c) t r))
def b1 (i : Bool) : Int := if i then 1 else 0

def zoneH (par Y : Int) : Bool := decide (-(26 + 9 * par) ≤ Y ∧ Y ≤ 26 + 9 * par)
def zoneG (par Y : Int) : Bool := decide (Y ≤ 62 + 9 * par)

/-- for `H → H`: the ranges of the single numbers -/
def okH1 (par : Int) (pn c : Nat) (s t : Int) (R : Row) (i j : Bool) : Bool :=
  okPat par (EH par c (s + b1 i) (t + b1 j)) R.ε R.sg (9 - 5 * pn) (12 + 4 * pn) 24 (12 + 4 * pn)
    (tend par (cty R.c i j)).1.1 (tend par (cty R.c i j)).2.1 (R.p i j)
def okH (par : Int) (pn c : Nat) (s t : Int) (R : Row) : Bool :=
  okSgn par R.sg && (sgnOut R.ε (csm c) (4 - s) == csm R.c) &&
  (sgnOut R.ε (csp c) (t - 4) == csp R.c) &&
  okH1 par pn c s t R false false && okH1 par pn c s t R true false &&
  okH1 par pn c s t R false true && okH1 par pn c s t R true true

theorem sn_zone {par : Int} {zone σ ε sg : Int → Bool} {Y : Int} (h : zone Y = true) :
    sn par zone σ ε sg Y = sg Y := by unfold sn; rw [h]; simp

theorem sn_out {par : Int} (hp : par = 0 ∨ par = 1) {zone σ ε sg : Int → Bool} {y u : Int}
    (hz : zone (9 * y + 2 * u) = false) (hy : y % 2 = par) (h1 : -4 ≤ u) (h2 : u ≤ 4) :
    sn par zone σ ε sg (9 * y + 2 * u) = sgnOut ε (σ y) u := by
  unfold sn; rw [hz]
  obtain ⟨a, b⟩ := zyu hp hy h1 h2
  unfold pr upc sgnOut
  rw [a, b]
  cases σ y <;> simp

theorem okSgn_spec {par : Int} (hp : par = 0 ∨ par = 1) {zone σ ε sg : Int → Bool}
    (h : okSgn par sg = true) (hz : ∀ z, 2 ≤ z → z ≤ 12 → zone z = true) :
    Sgn par (sn par zone σ ε sg) := by
  simp only [okSgn, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [sn_zone (hz _ (by omega) (by omega))] <;> assumption

/-- a decided comparison of `Int`s -/
theorem al_iff {c : Nat} {s r : Int} : al c s r = true ↔ 5 - s ≤ sgv (csm c) r := by simp [al]
theorem be_iff {b : Bool} {t r : Int} : be b t r = true ↔ sgv b r ≤ t - 5 := by simp [be]

theorem sgv_pr {par : Int} {σ : Int → Bool} {Y : Int} {b : Bool} (h : σ (zy par Y) = b) :
    sgv b (pr par σ Y) = zu par Y := by
  unfold pr sgv; rw [h]; cases b <;> simp

theorem b2_true : b2 true = 2 := rfl
theorem b2_false : b2 false = 0 := rfl
theorem b1_true : b1 true = 1 := rfl
theorem b1_false : b1 false = 0 := rfl

theorem stepH {par : Int} {pn : Nat} (hp : par = 0 ∨ par = 1) (hpn : par = pn) {a b s t : Int}
    {c : Nat} {R : Row} (ha : a % 2 = par) (hb : b % 2 = par) (ha2 : 2 + par ≤ a) (hb2 : 2 + par ≤ b)
    (hs0 : 0 ≤ s) (hs : s ≤ 8) (ht0 : 0 ≤ t) (ht : t ≤ 8) (hok : okH par pn c s t R = true)
    {σ : Int → Bool} (hσ : Sgn par σ) (hm : σ (-a - 2) = csm c) (hq : σ (b + 2) = csp c)
    (hP : ∀ i j : Bool, Path true σ (SH par (a + b2 i) (b + b2 j))
      (tend par (cty c i j)).1.1 (tend par (cty c i j)).2.1) :
    H par (9 * a + 8 + 2 * s) (9 * b + 8 + 2 * t) := by
  simp only [okH, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hok
  have hok1 : ∀ i j, okH1 par pn c s t R i j = true := by
    intro i j; cases i <;> cases j <;> assumption
  have zt : ∀ Y, zoneH par Y = true ↔ (-(26 + 9 * par) ≤ Y ∧ Y ≤ 26 + 9 * par) := by
    intro Y; simp [zoneH]
  have zf : ∀ Y, zoneH par Y = false ↔ ¬ (-(26 + 9 * par) ≤ Y ∧ Y ≤ 26 + 9 * par) := by
    intro Y; simp [zoneH]
  refine ⟨sn par (zoneH par) σ R.ε R.sg, R.c, okSgn_spec hp k0 ?_, ?_, ?_, ?_⟩
  · intro z h1 h2; rw [zt]; omega
  · have e : -(9 * a + 8 + 2 * s) - 2 = 9 * (-a - 2) + 2 * (4 - s) := by omega
    rw [e, sn_out hp ((zf _).2 (by omega)) (by omega) (by omega) (by omega), hm]; exact k1
  · have e : (9 * b + 8 + 2 * t) + 2 = 9 * (b + 2) + 2 * (t - 4) := by omega
    rw [e, sn_out hp ((zf _).2 (by omega)) (by omega) (by omega) (by omega), hq]; exact k2
  · intro i j
    have hi : b2 i = 2 * b1 i ∧ 0 ≤ b1 i ∧ b1 i ≤ 1 := by cases i <;> decide
    have hj : b2 j = 2 * b1 j ∧ 0 ≤ b1 j ∧ b1 j ≤ 1 := by cases j <;> decide
    refine okPat_blow hp (hok1 i j)
      (T := fun r => SH par (a + b2 (al c (s + b1 i) r)) (b + b2 (be (csp c) (t + b1 j) r)))
      (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    · intro r _ _; exact hP _ _
    · intro r _ _; exact tend_sgn hσ _
    · intro r y _ _ h
      refine ⟨h.2.2.1, fun u h1 h2 => (zf _).2 ?_⟩
      have := h.2.2; omega
    · rintro Y ⟨w, hw, rfl⟩; rw [zt]; omega
    · intro Y hY; rw [zt] at hY
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨((Y - par + 44) / 2).toNat, by omega, by omega⟩
      · rintro ⟨w, hw, rfl⟩
        unfold SH; omega
    · intro Y hY; rw [zf] at hY
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        obtain ⟨e, e1, e2, e3⟩ := zyu' hp h3
        refine ⟨h3, ?_⟩
        generalize hy : zy par Y = y at *
        generalize hu : zu par Y = u at *
        refine ⟨?_, ?_, e1, by omega⟩
        · by_cases hya : y = -a - 2
          · have : al c (s + b1 i) (pr par σ Y) = true := by
              rw [al_iff, sgv_pr (by rw [hy, hya]; exact hm), hu]; omega
            rw [this, b2_true]; omega
          · have : 0 ≤ b2 (al c (s + b1 i) (pr par σ Y)) := by unfold b2; split <;> omega
            omega
        · by_cases hya : y = b + 2
          · have : be (csp c) (t + b1 j) (pr par σ Y) = true := by
              rw [be_iff, sgv_pr (by rw [hy, hya]; exact hq), hu]; omega
            rw [this, b2_true]; omega
          · have : 0 ≤ b2 (be (csp c) (t + b1 j) (pr par σ Y)) := by unfold b2; split <;> omega
            omega
      · rintro ⟨h3, h1, h2, h4, h5⟩
        obtain ⟨e, e1, e2, e3⟩ := zyu' hp h3
        generalize hy : zy par Y = y at *
        generalize hu : zu par Y = u at *
        refine ⟨?_, ?_, h3, by omega⟩
        · by_cases hya : y = -a - 2
          · have : al c (s + b1 i) (pr par σ Y) = true := by
              cases h : al c (s + b1 i) (pr par σ Y)
              · rw [h, b2_false] at h1; omega
              · rfl
            rw [al_iff, sgv_pr (by rw [hy, hya]; exact hm), hu] at this; omega
          · have : b2 (al c (s + b1 i) (pr par σ Y)) ≤ 2 := by unfold b2; split <;> omega
            omega
        · by_cases hya : y = b + 2
          · have : be (csp c) (t + b1 j) (pr par σ Y) = true := by
              cases h : be (csp c) (t + b1 j) (pr par σ Y)
              · rw [h, b2_false] at h2; omega
              · rfl
            rw [be_iff, sgv_pr (by rw [hy, hya]; exact hq), hu] at this; omega
          · have : b2 (be (csp c) (t + b1 j) (pr par σ Y)) ≤ 2 := by unfold b2; split <;> omega
            omega

/-! ### from `G` -/

def EG (par : Int) (c : Bool) (s : Int) (r : Int) : End × End := tG par (c == be c s r)

def okG1 (par : Int) (pn : Nat) (c : Bool) (s : Int) (R : Row) (c' j : Bool) (P : Nat) : Bool :=
  okPat par (EG par c (s + b1 j)) R.ε R.sg 26 (28 + 4 * pn) (54 + 4 * pn) 0
    (tG par (c' == j)).1.1 (tG par (c' == j)).2.1 P
/-- `G → G`; the row uses only `p00` (first set) and `p01` -/
def okG (par : Int) (pn : Nat) (c : Bool) (s : Int) (R : Row) : Bool :=
  R.sg (8 + par) && !R.sg (12 + par) && R.sg (10 + 5 * par) &&
  okG1 par pn c s R (sgnOut R.ε c (s - 4)) false R.p00 &&
  okG1 par pn c s R (sgnOut R.ε c (s - 4)) true R.p01

/-- `G → H` -/
def okGH1 (par : Int) (pn A : Nat) (c : Bool) (s : Int) (R : Row) (i j : Bool) : Bool :=
  let w1 := (44 - A - 2 * i.toNat - pn) / 2
  okPat par (EG par c (s + b1 j)) R.ε R.sg w1 (21 - pn - w1) 24 (30 + 4 * pn)
    (tend par (cty R.c i j)).1.1 (tend par (cty R.c i j)).2.1 (R.p i j)
def okGH (par : Int) (pn A : Nat) (c : Bool) (s : Int) (R : Row) : Bool :=
  okSgn par R.sg && (R.sg (-(A : Int) - 2) == csm R.c) &&
  (sgnOut R.ε c (s - 4) == csp R.c) &&
  okGH1 par pn A c s R false false && okGH1 par pn A c s R true false &&
  okGH1 par pn A c s R false true && okGH1 par pn A c s R true true

section
variable {par : Int} {b s : Int} {c : Bool} {σ : Int → Bool}

theorem zG (Y : Int) : zoneG par Y = true ↔ Y ≤ 62 + 9 * par := by simp [zoneG]
theorem zG' (Y : Int) : zoneG par Y = false ↔ 62 + 9 * par < Y := by
  simp [zoneG]

/-- which `Y` outside the zone are reached -/
theorem G_cover (hp : par = 0 ∨ par = 1) (hb : b % 2 = par) (hq : σ (b + 2) = c)
    (hs0 : 0 ≤ s) (hs : s ≤ 9) {Y : Int} (hY : 62 + 9 * par < Y) (h3 : Y % 2 = par) :
    Y ≤ 9 * b + 8 + 2 * s ↔ SG par (b + b2 (be c s (pr par σ Y))) (zy par Y) := by
  obtain ⟨e, e1, e2, e3⟩ := zyu' hp h3
  generalize hy : zy par Y = y at *
  generalize hu : zu par Y = u at *
  by_cases hya : y = b + 2
  · have k : be c s (pr par σ Y) = true ↔ u ≤ s - 5 := by
      rw [be_iff, sgv_pr (by rw [hy, hya]; exact hq), hu]
    unfold SG
    cases h : be c s (pr par σ Y)
    · rw [h] at k; simp only [Bool.false_eq_true, false_iff] at k; rw [b2_false]; omega
    · rw [h] at k; simp only [true_iff] at k; rw [b2_true]; omega
  · have : 0 ≤ b2 (be c s (pr par σ Y)) ∧ b2 (be c s (pr par σ Y)) ≤ 2 := by
      unfold b2; split <;> omega
    unfold SG; omega

theorem G_zone (_ : par = 0 ∨ par = 1) {r y : Int} {B : Int} (h : SG par B y) (_ : -4 ≤ r) :
    y % 2 = par ∧ ∀ u, -4 ≤ u → u ≤ 4 → zoneG par (9 * y + 2 * u) = false := by
  refine ⟨h.2.2, fun u h1 h2 => (zG' _).2 ?_⟩
  have := h.1; have := h.2.2; omega

end

theorem stepG {par : Int} {pn : Nat} (hp : par = 0 ∨ par = 1) (hpn : par = pn) {b s : Int} {c : Bool}
    {R : Row} (hb : b % 2 = par) (hb2 : 6 + par ≤ b) (hs0 : 0 ≤ s) (hs : s ≤ 8)
    (hok : okG par pn c s R = true)
    {σ : Int → Bool} (hσ : SgnG par σ) (hq : σ (b + 2) = c)
    (hP : ∀ j : Bool, Path true σ (SG par (b + b2 j)) (tG par (c == j)).1.1 (tG par (c == j)).2.1) :
    G par (9 * b + 8 + 2 * s) := by
  simp only [okG, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := hok
  have zz : ∀ z, z ≤ 62 → zoneG par z = true := fun z h => (zG z).2 (by omega)
  refine ⟨sn par (zoneG par) σ R.ε R.sg, sgnOut R.ε c (s - 4), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [sn_zone (zz _ (by omega))]; exact k1
  · rw [sn_zone (zz _ (by omega))]; exact k2
  · rw [sn_zone (zz _ (by omega))]; exact k3
  · have e : (9 * b + 8 + 2 * s) + 2 = 9 * (b + 2) + 2 * (s - 4) := by omega
    rw [e, sn_out hp ((zG' _).2 (by omega)) (by omega) (by omega) (by omega), hq]
  · intro j
    have hj : b2 j = 2 * b1 j ∧ 0 ≤ b1 j ∧ b1 j ≤ 1 := by cases j <;> decide
    have k : ∃ P, okG1 par pn c s R (sgnOut R.ε c (s - 4)) j P = true := by
      cases j
      · exact ⟨_, k4⟩
      · exact ⟨_, k5⟩
    obtain ⟨P, k⟩ := k
    refine okPat_blow hp k (T := fun r => SG par (b + b2 (be c (s + b1 j) r)))
      (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    · intro r _ _; exact hP _
    · intro r _ _; exact tG_sgn hσ _
    · intro r y h1 _ h; exact G_zone hp h h1
    · rintro Y ⟨w, hw, rfl⟩; rw [zG]; omega
    · intro Y hY; rw [zG] at hY
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨((Y - par + 44) / 2).toNat, by omega, by omega⟩
      · rintro ⟨w, hw, rfl⟩
        unfold SG; omega
    · intro Y hY; rw [zG'] at hY
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h3, (G_cover hp hb hq (by omega) (by omega) hY h3).1 (by omega)⟩
      · rintro ⟨h3, h⟩
        have := (G_cover (s := s + b1 j) hp hb hq (by omega) (by omega) hY h3).2 h
        exact ⟨by omega, by omega, h3⟩

theorem stepGH {par : Int} {pn A : Nat} (hp : par = 0 ∨ par = 1) (hpn : par = pn) {b s : Int}
    {c : Bool} {R : Row} (hA : (A : Int) % 2 = par) (hA2 : 2 + pn ≤ A) (hA3 : A + pn ≤ 42)
    (hb : b % 2 = par) (hb2 : 6 + par ≤ b) (hs0 : 0 ≤ s) (hs : s ≤ 8)
    (hok : okGH par pn A c s R = true)
    {σ : Int → Bool} (hσ : SgnG par σ) (hq : σ (b + 2) = c)
    (hP : ∀ j : Bool, Path true σ (SG par (b + b2 j)) (tG par (c == j)).1.1 (tG par (c == j)).2.1) :
    H par A (9 * b + 8 + 2 * s) := by
  simp only [okGH, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hok
  have hok1 : ∀ i j, okGH1 par pn A c s R i j = true := by
    intro i j; cases i <;> cases j <;> assumption
  have zz : ∀ z, z ≤ 62 → zoneG par z = true := fun z h => (zG z).2 (by omega)
  refine ⟨sn par (zoneG par) σ R.ε R.sg, R.c, okSgn_spec hp k0 ?_, ?_, ?_, ?_⟩
  · intro z h1 h2; exact zz _ (by omega)
  · rw [sn_zone (zz _ (by omega))]; exact k1
  · have e : (9 * b + 8 + 2 * s) + 2 = 9 * (b + 2) + 2 * (s - 4) := by omega
    rw [e, sn_out hp ((zG' _).2 (by omega)) (by omega) (by omega) (by omega), hq]; exact k2
  · intro i j
    have hi : b2 i = 2 * (i.toNat : Int) ∧ i.toNat ≤ 1 := by cases i <;> decide
    have hj : b2 j = 2 * b1 j ∧ 0 ≤ b1 j ∧ b1 j ≤ 1 := by cases j <;> decide
    refine okPat_blow hp (hok1 i j) (T := fun r => SG par (b + b2 (be c (s + b1 j) r)))
      (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    · intro r _ _; exact hP _
    · intro r _ _; exact tG_sgn hσ _
    · intro r y h1 _ h; exact G_zone hp h h1
    · rintro Y ⟨w, hw, rfl⟩; rw [zG]; omega
    · intro Y hY; rw [zG] at hY
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨((Y - par + 44) / 2).toNat, by omega, by omega⟩
      · rintro ⟨w, hw, rfl⟩
        unfold SH; omega
    · intro Y hY; rw [zG'] at hY
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h3, (G_cover hp hb hq (by omega) (by omega) hY h3).1 (by omega)⟩
      · rintro ⟨h3, h⟩
        have := (G_cover (s := s + b1 j) hp hb hq (by omega) (by omega) hY h3).2 h
        exact ⟨by omega, by omega, h3, by omega⟩

/-! ### tables -/

/-- `f k R` for the rows `R` of a list, `k` counting from `k0` -/
def chkL (f : Nat → Row → Bool) : Nat → List Row → Bool
  | _, [] => true
  | k, R :: L => f k R && chkL f (k + 1) L

theorem chkL_spec {f : Nat → Row → Bool} : ∀ (L : List Row) (k0 : Nat), chkL f k0 L = true →
    ∀ k, k0 ≤ k → k < k0 + L.length → ∃ R, f k R = true
  | [], k0, _, k, h1, h2 => by simp at h2; omega
  | R :: L, k0, h, k, h1, h2 => by
    simp only [chkL, Bool.and_eq_true] at h
    by_cases e : k = k0
    · subst e; exact ⟨R, h.1⟩
    · exact chkL_spec L (k0 + 1) h.2 k (by omega) (by simp at h2; omega)

/-- index `k = 324 par + 81 c + 9 s + t` -/
def fH (k : Nat) (R : Row) : Bool :=
  okH ((k / 324 : Nat) : Int) (k / 324) (k / 81 % 4) ((k / 9 % 9 : Nat) : Int) ((k % 9 : Nat) : Int) R
/-- index `k = 18 par + 9 c + s` -/
def fG (k : Nat) (R : Row) : Bool :=
  okG ((k / 18 : Nat) : Int) (k / 18) (k / 9 % 2 == 1) ((k % 9 : Nat) : Int) R
/-- index `k = 18 A + 9 c + s` -/
def fGH (k : Nat) (R : Row) : Bool :=
  okGH ((k / 18 % 2 : Nat) : Int) (k / 18 % 2) (k / 18) (k / 9 % 2 == 1) ((k % 9 : Nat) : Int) R

end K2C
