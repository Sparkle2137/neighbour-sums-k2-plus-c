import K2C.Main
/-
  Part 10 (c = 2, ..., 7): from `G` to one plain path on `[-A, 9b+8+2s]` for small `A`.
  Here the path need not avoid the core, so `A = 0, ..., 5` all work.
-/
namespace K2C

/-- a joining pattern for one plain path: signs, ends, digits -/
structure RowO where
  em : Nat
  sm : Nat
  a : Int
  b : Int
  p : Nat

def RowO.ε (R : RowO) (r : Int) : Bool := Nat.testBit R.em (r + 4).toNat
def RowO.sg (R : RowO) (z : Int) : Bool := Nat.testBit R.sm (z + 44).toNat

/-- singles: every number of `[-A, 62 + 9 par]` of the right parity -/
def okGO (par : Int) (pn A : Nat) (c : Bool) (s : Int) (R : RowO) : Bool :=
  okPat par (EG par c s) R.ε R.sg ((44 - A - pn) / 2) (54 + 4 * pn - (44 - A - pn) / 2) (54 + 4 * pn) 0
    R.a R.b R.p

theorem stepGO {par : Int} {pn A : Nat} (hp : par = 0 ∨ par = 1) (hpn : par = pn) {b s : Int}
    {c : Bool} {R : RowO} (hA : (A : Int) % 2 = par) (hA3 : A + pn ≤ 44)
    (hb : b % 2 = par) (hb2 : 6 + par ≤ b) (hs0 : 0 ≤ s) (hs : s ≤ 8)
    (hok : okGO par pn A c s R = true)
    {σ : Int → Bool} (hσ : SgnG par σ) (hq : σ (b + 2) = c)
    (hP : ∀ j : Bool, Path true σ (SG par (b + b2 j)) (tG par (c == j)).1.1 (tG par (c == j)).2.1) :
    Ord (A : Int) (9 * b + 8 + 2 * s) := by
  refine ⟨true, sn par (zoneG par) σ R.ε R.sg, R.a, R.b, ?_⟩
  refine okPat_blow hp hok (T := fun r => SG par (b + b2 (be c s r))) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · intro r _ _; exact hP _
  · intro r _ _; exact tG_sgn hσ _
  · intro r y h1 _ h; exact G_zone hp h h1
  · rintro Y ⟨w, hw, rfl⟩; rw [zG]; omega
  · intro Y hY; rw [zG] at hY
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨((Y - par + 44) / 2).toNat, by omega, by omega⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by omega, by omega, by omega⟩
  · intro Y hY; rw [zG'] at hY
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by omega, (G_cover hp hb hq (by omega) (by omega) hY (by omega)).1 h2⟩
    · rintro ⟨h3, h⟩
      have := (G_cover hp hb hq (by omega) (by omega) hY h3).2 h
      exact ⟨by omega, this, by omega⟩

/-- index `k = 18 A + 9 c + s` -/
def fGO (k : Nat) (R : RowO) : Bool :=
  okGO ((k / 18 % 2 : Nat) : Int) (k / 18 % 2) (k / 18) (k / 9 % 2 == 1) ((k % 9 : Nat) : Int) R

def chkLO (f : Nat → RowO → Bool) : Nat → List RowO → Bool
  | _, [] => true
  | k, R :: L => f k R && chkLO f (k + 1) L

theorem chkLO_spec {f : Nat → RowO → Bool} : ∀ (L : List RowO) (k0 : Nat), chkLO f k0 L = true →
    ∀ k, k0 ≤ k → k < k0 + L.length → ∃ R, f k R = true
  | [], k0, _, k, h1, h2 => by simp at h2; omega
  | R :: L, k0, h, k, h1, h2 => by
    simp only [chkLO, Bool.and_eq_true] at h
    by_cases e : k = k0
    · subst e; exact ⟨R, h.1⟩
    · exact chkLO_spec L (k0 + 1) h.2 k (by omega) (by simp at h2; omega)

end K2C
