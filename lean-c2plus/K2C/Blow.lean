import K2C.Core
/-
  Part 2: blowing up by 9 and joining the nine pieces and the single numbers.
  In doubled coordinates piece `r` replaces `y` by `9 y ± 2 r`, the sign being that of `y`.
-/
namespace K2C

/-- a token of a joining pattern: a single number, or piece `r` (possibly reversed) -/
inductive Tok
  | s (z : Int)
  | p (r : Int) (rev : Bool)

/-- a number with its sign -/
abbrev End := Int × Bool

/-- the `y` and the `u` of `Y = 9 y + 2 u` -/
def zy (par Y : Int) : Int := 2 * ((Y - 9 * par + 8) / 18) + par
def zu (par Y : Int) : Int := (Y - 9 * par + 8) % 18 / 2 - 4

theorem zyu {par y u : Int} (_ : par = 0 ∨ par = 1) (hy : y % 2 = par) (h1 : -4 ≤ u) (h2 : u ≤ 4) :
    zy par (9 * y + 2 * u) = y ∧ zu par (9 * y + 2 * u) = u := by
  unfold zy zu; omega

theorem zyu' {par Y : Int} (_ : par = 0 ∨ par = 1) (hy : Y % 2 = par) :
    Y = 9 * zy par Y + 2 * zu par Y ∧ zy par Y % 2 = par ∧ -4 ≤ zu par Y ∧ zu par Y ≤ 4 := by
  unfold zy zu; omega

def upv (r : Int) (e : End) : Int := 9 * e.1 + 2 * (if e.2 then r else -r)
def upc (ε : Int → Bool) (r : Int) (e : End) : Bool := if e.2 then ε r else !ε r
def up (σ : Int → Bool) (r y : Int) : Int := upv r (y, σ y)

/-- the piece that contains `Y` -/
def pr (par : Int) (σ : Int → Bool) (Y : Int) : Int :=
  if σ (zy par Y) then zu par Y else -zu par Y

/-- the new sign function -/
def sn (par : Int) (zone σ ε sg : Int → Bool) (Y : Int) : Bool :=
  if zone Y then sg Y else upc ε (pr par σ Y) (zy par Y, σ (zy par Y))

section
variable {par : Int} {zone σ ε sg : Int → Bool} {r y : Int}

theorem up_spec (hp : par = 0 ∨ par = 1) (hy : y % 2 = par) (h1 : -4 ≤ r) (h2 : r ≤ 4) :
    zy par (up σ r y) = y ∧ pr par σ (up σ r y) = r := by
  unfold up upv
  cases h : σ y
  · have := zyu (u := -r) hp hy (by omega) (by omega)
    simp only [Bool.false_eq_true, if_false]
    refine ⟨this.1, ?_⟩
    unfold pr; rw [this.1, this.2, h]; simp
  · have := zyu (u := r) hp hy (by omega) (by omega)
    simp only [if_true]
    refine ⟨this.1, ?_⟩
    unfold pr; rw [this.1, this.2, h]; simp

theorem sn_up (hp : par = 0 ∨ par = 1) (hy : y % 2 = par) (h1 : -4 ≤ r) (h2 : r ≤ 4)
    (hz : zone (up σ r y) = false) :
    sn par zone σ ε sg (up σ r y) = upc ε r (y, σ y) := by
  unfold sn; rw [hz, (up_spec hp hy h1 h2).1, (up_spec hp hy h1 h2).2]; simp

theorem up_pr (hp : par = 0 ∨ par = 1) {Y : Int} (hy : Y % 2 = par) :
    up σ (pr par σ Y) (zy par Y) = Y ∧ -4 ≤ pr par σ Y ∧ pr par σ Y ≤ 4 := by
  obtain ⟨h, _, h1, h2⟩ := zyu' hp hy
  unfold up upv pr
  cases σ (zy par Y) <;> simp <;> omega

theorem Rel_up (hp : par = 0 ∨ par = 1) {x : Int} (hx : x % 2 = par) (hy : y % 2 = par)
    (h1 : -4 ≤ r) (h2 : r ≤ 4)
    (zx : zone (up σ r x) = false) (zy : zone (up σ r y) = false) (h : Rel true σ x y) :
    Rel true (sn par zone σ ε sg) (up σ r x) (up σ r y) := by
  obtain ⟨⟨k, hk⟩, hs⟩ := h
  have hs := hs rfl
  refine ⟨⟨3 * k, ?_⟩, fun _ => ?_⟩
  · have e : (3 * k) * (3 * k) = 9 * (k * k) := by
      rw [Nat.mul_mul_mul_comm]
    rw [e]
    unfold up upv
    cases h : σ y <;> simp [h] at hs <;> simp only [hs, h] <;> simp <;> omega
  · rw [sn_up hp hx h1 h2 zx, sn_up hp hy h1 h2 zy, hs]
    unfold upc; cases σ y <;> simp

end

/-! ### tokens -/

def inT (E : Int → End × End) (ε sg : Int → Bool) : Tok → End
  | .s z => (z, sg z)
  | .p r false => (upv r (E r).1, upc ε r (E r).1)
  | .p r true => (upv r (E r).2, upc ε r (E r).2)
def outT (E : Int → End × End) (ε sg : Int → Bool) : Tok → End
  | .s z => (z, sg z)
  | .p r false => (upv r (E r).2, upc ε r (E r).2)
  | .p r true => (upv r (E r).1, upc ε r (E r).1)

def J (E : Int → End × End) (ε sg : Int → Bool) (t u : Tok) : Bool :=
  isSq ((outT E ε sg t).1 + (inT E ε sg u).1) && ((outT E ε sg t).2 != (inT E ε sg u).2)

def keyT : Tok → Bool × Int
  | .s z => (true, z)
  | .p r _ => (false, r)

theorem blow {par : Int} (hp : par = 0 ∨ par = 1) {σ ε sg zone : Int → Bool}
    {T : Int → Int → Prop} {E : Int → End × End} {S' : Int → Prop}
    (hl : ∀ r, -4 ≤ r → r ≤ 4 → Path true σ (T r) (E r).1.1 (E r).2.1)
    (hE : ∀ r, -4 ≤ r → r ≤ 4 → σ (E r).1.1 = (E r).1.2 ∧ σ (E r).2.1 = (E r).2.2)
    (hT : ∀ r y, -4 ≤ r → r ≤ 4 → T r y → y % 2 = par ∧
      ∀ u, -4 ≤ u → u ≤ 4 → zone (9 * y + 2 * u) = false)
    {t : Tok} {W : List Tok} (hc : chain (J E ε sg) t W = true)
    (hr : ∀ r, (false, r) ∈ (t :: W).map keyT ↔ -4 ≤ r ∧ r ≤ 4)
    (hz : ∀ z, (true, z) ∈ (t :: W).map keyT → zone z = true)
    (hk : ((t :: W).map keyT).Nodup)
    (hS1 : ∀ Y, zone Y = true → (S' Y ↔ (true, Y) ∈ (t :: W).map keyT))
    (hS2 : ∀ Y, zone Y = false → (S' Y ↔ Y % 2 = par ∧ T (pr par σ Y) (zy par Y))) :
    Path true (sn par zone σ ε sg) S' (inT E ε sg t).1 (outT E ε sg (lastT t W)).1 := by
  -- choose the lists
  have hl' : ∀ r, ∃ l : List Int, -4 ≤ r → r ≤ 4 →
      l.Nodup ∧ (∀ z, z ∈ l ↔ T r z) ∧ Walk (Rel true σ) (E r).1.1 (E r).2.1 l := by
    intro r
    by_cases h : -4 ≤ r ∧ r ≤ 4
    · obtain ⟨l, hl⟩ := hl r h.1 h.2; exact ⟨l, fun _ _ => hl⟩
    · exact ⟨[], fun a b => absurd ⟨a, b⟩ h⟩
  let l := fun r => Classical.choose (hl' r)
  have hl2 : ∀ r, -4 ≤ r → r ≤ 4 →
      (l r).Nodup ∧ (∀ z, z ∈ l r ↔ T r z) ∧ Walk (Rel true σ) (E r).1.1 (E r).2.1 (l r) :=
    fun r => Classical.choose_spec (hl' r)
  let σ' := sn par zone σ ε sg
  let L : Tok → List Int := fun
    | .s z => [z]
    | .p r false => (l r).map (up σ r)
    | .p r true => ((l r).map (up σ r)).reverse
  have upz : ∀ r y, -4 ≤ r → r ≤ 4 → T r y → y % 2 = par ∧ zone (up σ r y) = false := by
    intro r y h1 h2 h
    obtain ⟨a, b⟩ := hT r y h1 h2 h
    refine ⟨a, ?_⟩
    unfold up upv
    cases σ y
    · exact b (-r) (by omega) (by omega)
    · exact b r h1 h2
  have hrr : ∀ r v, Tok.p r v ∈ t :: W → -4 ≤ r ∧ r ≤ 4 := fun r v h =>
    (hr r).1 (List.mem_map.2 ⟨_, h, rfl⟩)
  have hw0 : ∀ r, -4 ≤ r → r ≤ 4 →
      Walk (Rel true σ') (upv r (E r).1) (upv r (E r).2) ((l r).map (up σ r)) := by
    intro r h1 h2
    obtain ⟨_, m, w⟩ := hl2 r h1 h2
    have := w.map (S := Rel true σ') (up σ r) (fun x y hx hy h =>
      have a := upz r x h1 h2 ((m x).1 hx)
      have b := upz r y h1 h2 ((m y).1 hy)
      Rel_up hp a.1 b.1 h1 h2 a.2 b.2 h)
    unfold up at this
    rw [(hE r h1 h2).1, (hE r h1 h2).2] at this
    exact this
  have hw : ∀ u ∈ t :: W, Walk (Rel true σ') (inT E ε sg u).1 (outT E ε sg u).1 (L u) := by
    intro u hu
    match u, hu with
    | .s z, _ => exact .one z
    | .p r false, hu => exact hw0 r (hrr r _ hu).1 (hrr r _ hu).2
    | .p r true, hu => exact (hw0 r (hrr r _ hu).1 (hrr r _ hu).2).reverse Rel.symm
  -- signs at the ends of the tokens
  have es : ∀ r, -4 ≤ r → r ≤ 4 → σ' (upv r (E r).1) = upc ε r (E r).1 ∧
      σ' (upv r (E r).2) = upc ε r (E r).2 := by
    intro r h1 h2
    obtain ⟨_, m, w⟩ := hl2 r h1 h2
    have a := upz r _ h1 h2 ((m _).1 w.mem_left)
    have b := upz r _ h1 h2 ((m _).1 w.mem_right)
    have a' := sn_up (ε := ε) (sg := sg) hp a.1 h1 h2 a.2
    have b' := sn_up (ε := ε) (sg := sg) hp b.1 h1 h2 b.2
    unfold up at a' b'
    rw [(hE r h1 h2).1] at a'
    rw [(hE r h1 h2).2] at b'
    exact ⟨a', b'⟩
  have ss : ∀ z, Tok.s z ∈ t :: W → σ' z = sg z := by
    intro z hu
    have : zone z = true := hz z (List.mem_map.2 ⟨_, hu, rfl⟩)
    simp only [σ', sn, this, if_true]
  have sin : ∀ u ∈ t :: W, σ' (inT E ε sg u).1 = (inT E ε sg u).2 := by
    intro u hu
    match u, hu with
    | .s z, hu => exact ss z hu
    | .p r false, hu => exact (es r (hrr r _ hu).1 (hrr r _ hu).2).1
    | .p r true, hu => exact (es r (hrr r _ hu).1 (hrr r _ hu).2).2
  have sout : ∀ u ∈ t :: W, σ' (outT E ε sg u).1 = (outT E ε sg u).2 := by
    intro u hu
    match u, hu with
    | .s z, hu => exact ss z hu
    | .p r false, hu => exact (es r (hrr r _ hu).1 (hrr r _ hu).2).2
    | .p r true, hu => exact (es r (hrr r _ hu).1 (hrr r _ hu).2).1
  have ndup : ∀ u ∈ t :: W, (L u).Nodup := by
    have key : ∀ r, -4 ≤ r → r ≤ 4 → ((l r).map (up σ r)).Nodup := by
      intro r h1 h2
      obtain ⟨n, m, _⟩ := hl2 r h1 h2
      unfold List.Nodup
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ n
      intro a b ha hb hab e
      have a1 := (up_spec (σ := σ) hp (upz r a h1 h2 ((m a).1 ha)).1 h1 h2).1
      have b1 := (up_spec (σ := σ) hp (upz r b h1 h2 ((m b).1 hb)).1 h1 h2).1
      exact hab (a1.symm.trans ((congrArg _ e).trans b1))
    intro u hu
    match u, hu with
    | .s z, _ => simp [L]
    | .p r false, hu => exact key r (hrr r _ hu).1 (hrr r _ hu).2
    | .p r true, hu => exact List.pairwise_reverse.2 ((key r (hrr r _ hu).1 (hrr r _ hu).2).imp Ne.symm)
  let ky : Int → Bool × Int := fun Y => if zone Y then (true, Y) else (false, pr par σ Y)
  have mem0 : ∀ r Y, -4 ≤ r → r ≤ 4 → (Y ∈ (l r).map (up σ r) ↔
      zone Y = false ∧ Y % 2 = par ∧ pr par σ Y = r ∧ T r (zy par Y)) := by
    intro r Y h1 h2
    obtain ⟨_, m, _⟩ := hl2 r h1 h2
    rw [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have a := upz r y h1 h2 ((m y).1 hy)
      have b := up_spec (σ := σ) hp a.1 h1 h2
      refine ⟨a.2, ?_, b.2, by rw [b.1]; exact (m y).1 hy⟩
      unfold up upv; have := a.1; split <;> omega
    · rintro ⟨_, hY, e, hT'⟩
      refine ⟨zy par Y, (m _).2 hT', ?_⟩
      have := (up_pr (σ := σ) hp hY).1
      rw [e] at this; exact this
  have hky : ∀ u ∈ t :: W, ∀ Y ∈ L u, ky Y = keyT u := by
    intro u hu Y hY
    match u, hu with
    | .s z, hu =>
      have : zone z = true := hz z (List.mem_map.2 ⟨_, hu, rfl⟩)
      simp only [L, List.mem_singleton] at hY
      subst hY; simp [ky, this, keyT]
    | .p r false, hu =>
      obtain ⟨a, _, b, _⟩ := (mem0 r Y (hrr r _ hu).1 (hrr r _ hu).2).1 hY
      simp [ky, a, b, keyT]
    | .p r true, hu =>
      obtain ⟨a, _, b, _⟩ := (mem0 r Y (hrr r _ hu).1 (hrr r _ hu).2).1 (List.mem_reverse.1 hY)
      simp [ky, a, b, keyT]
  refine ⟨(t :: W).flatMap L, glue_nodup keyT ky _ hk ndup hky, ?_, ?_⟩
  · intro Y
    rw [List.mem_flatMap]
    cases hzY : zone Y
    · rw [hS2 Y hzY]
      constructor
      · rintro ⟨u, hu, hY⟩
        match u, hu with
        | .s z, hu =>
          simp only [L, List.mem_singleton] at hY
          subst hY
          have := hz Y (List.mem_map.2 ⟨_, hu, rfl⟩)
          rw [hzY] at this; simp at this
        | .p r false, hu =>
          obtain ⟨_, a, b, c⟩ := (mem0 r Y (hrr r _ hu).1 (hrr r _ hu).2).1 hY
          exact ⟨a, by rw [b]; exact c⟩
        | .p r true, hu =>
          obtain ⟨_, a, b, c⟩ := (mem0 r Y (hrr r _ hu).1 (hrr r _ hu).2).1 (List.mem_reverse.1 hY)
          exact ⟨a, by rw [b]; exact c⟩
      · rintro ⟨a, b⟩
        have hr1 := (up_pr (σ := σ) hp a).2
        obtain ⟨u, hu, e⟩ := List.mem_map.1 ((hr (pr par σ Y)).2 hr1)
        refine ⟨u, hu, ?_⟩
        have := (mem0 _ Y hr1.1 hr1.2).2 ⟨hzY, a, rfl, b⟩
        match u, e with
        | .p r false, e => simp only [keyT, Prod.mk.injEq, true_and] at e; rw [← e] at this; exact this
        | .p r true, e =>
          simp only [keyT, Prod.mk.injEq, true_and] at e; rw [← e] at this
          exact List.mem_reverse.2 this
    · rw [hS1 Y hzY]
      constructor
      · rintro ⟨u, hu, hY⟩
        have := hky u hu Y hY
        simp only [ky, hzY, if_true] at this
        rw [this]; exact List.mem_map.2 ⟨u, hu, rfl⟩
      · intro h
        obtain ⟨u, hu, e⟩ := List.mem_map.1 h
        refine ⟨u, hu, ?_⟩
        match u, e with
        | .s z, e => simp only [keyT, Prod.mk.injEq, true_and] at e; simp [L, e]
  · refine glue_walk (J := J E ε sg) W t hc ?_ hw
    intro u hu v hv h
    simp only [J, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    refine ⟨isSq_spec h.1, fun _ => ?_⟩
    rw [sout u hu, sin v hv]
    revert h; cases (outT E ε sg u).2 <;> cases (inT E ε sg v).2 <;> simp

/-! ### the checker for one pattern -/

/-- the `n` lowest base-128 digits -/
def digs : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, P => P % 128 :: digs n (P / 128)

theorem digs_length : ∀ n P, (digs n P).length = n
  | 0, _ => rfl
  | n + 1, P => by simp [digs, digs_length n]

def dtok (par : Int) (t : Nat) : Tok :=
  if t < 18 then .p (((t / 2 : Nat) : Int) - 4) (t % 2 == 1)
  else .s (2 * ((t - 18 : Nat) : Int) + par - 44)

def keyN (t : Nat) : Nat := if t < 18 then t / 2 else t - 9
def ofKey (par : Int) (k : Nat) : Bool × Int :=
  if k < 9 then (false, (k : Int) - 4) else (true, 2 * ((k - 9 : Nat) : Int) + par - 44)

theorem key_dtok (par : Int) (t : Nat) : keyT (dtok par t) = ofKey par (keyN t) := by
  unfold dtok keyN ofKey
  by_cases h : t < 18
  · have : t / 2 < 9 := by omega
    simp [h, this, keyT]
  · have : ¬ t - 9 < 9 := by omega
    have e : t - 9 - 9 = t - 18 := by omega
    simp [h, this, keyT, e]

def maskK : List Nat → Nat
  | [] => 0
  | t :: l => maskK l ||| 1 <<< keyN t

theorem maskK_bit : ∀ (l : List Nat) (i : Nat), (maskK l).testBit i = true → i ∈ l.map keyN
  | [], i, h => by simp [maskK] at h
  | t :: l, i, h => by
    rw [maskK, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | h
    · exact List.mem_map.2 (by
        obtain ⟨a, b, c⟩ := List.mem_map.1 (maskK_bit l i h); exact ⟨a, by simp [b], c⟩)
    · simp [h]

/-- pattern `P` with singles `2w+par-44`, `w ∈ [w1,w1+n1) ∪ [w2,w2+n2)`, from `a` to `b` -/
def okPat (par : Int) (E : Int → End × End) (ε sg : Int → Bool) (w1 n1 w2 n2 : Nat)
    (a b : Int) (P : Nat) : Bool :=
  match digs (9 + n1 + n2) P with
  | [] => false
  | d :: ds => (maskK (d :: ds) == rm3 0 9 (9 + w1) n1 (9 + w2) n2) &&
    chain (J E ε sg) (dtok par d) (ds.map (dtok par)) &&
    ((inT E ε sg (dtok par d)).1 == a) &&
    ((outT E ε sg (lastT (dtok par d) (ds.map (dtok par)))).1 == b)

def Sing (par : Int) (w1 n1 w2 n2 : Nat) (Y : Int) : Prop :=
  ∃ w : Nat, ((w1 ≤ w ∧ w < w1 + n1) ∨ (w2 ≤ w ∧ w < w2 + n2)) ∧ Y = 2 * (w : Int) + par - 44

theorem okPat_blow {par : Int} (hp : par = 0 ∨ par = 1) {σ ε sg zone : Int → Bool}
    {T : Int → Int → Prop} {E : Int → End × End} {S' : Int → Prop} {w1 n1 w2 n2 P : Nat} {a b : Int}
    (hok : okPat par E ε sg w1 n1 w2 n2 a b P = true) (hw12 : w1 + n1 ≤ w2)
    (hl : ∀ r, -4 ≤ r → r ≤ 4 → Path true σ (T r) (E r).1.1 (E r).2.1)
    (hE : ∀ r, -4 ≤ r → r ≤ 4 → σ (E r).1.1 = (E r).1.2 ∧ σ (E r).2.1 = (E r).2.2)
    (hT : ∀ r y, -4 ≤ r → r ≤ 4 → T r y → y % 2 = par ∧
      ∀ u, -4 ≤ u → u ≤ 4 → zone (9 * y + 2 * u) = false)
    (hz : ∀ Y, Sing par w1 n1 w2 n2 Y → zone Y = true)
    (hS1 : ∀ Y, zone Y = true → (S' Y ↔ Sing par w1 n1 w2 n2 Y))
    (hS2 : ∀ Y, zone Y = false → (S' Y ↔ Y % 2 = par ∧ T (pr par σ Y) (zy par Y))) :
    Path true (sn par zone σ ε sg) S' a b := by
  unfold okPat at hok
  split at hok
  · simp at hok
  · rename_i d ds hd
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hm, hc⟩, ha⟩, hb⟩ := hok
    have hlen : ((d :: ds).map keyN).length = 9 + n1 + n2 := by
      rw [List.length_map, ← hd, digs_length]
    obtain ⟨nd, mem⟩ := cov3 (maskK_bit (d :: ds)) hm hlen (by omega) (by omega)
    have e : (dtok par d :: ds.map (dtok par)).map keyT = ((d :: ds).map keyN).map (ofKey par) := by
      rw [← List.map_cons (f := dtok par), List.map_map, List.map_map]
      exact List.map_congr_left (fun t _ => key_dtok par t)
    have m1 : ∀ r, (false, r) ∈ (dtok par d :: ds.map (dtok par)).map keyT ↔ -4 ≤ r ∧ r ≤ 4 := by
      intro r
      rw [e, List.mem_map]
      constructor
      · rintro ⟨k, hk, h⟩
        unfold ofKey at h
        split at h
        · simp only [Prod.mk.injEq, true_and] at h; omega
        · simp at h
      · intro h
        refine ⟨(r + 4).toNat, (mem _).2 (.inl (by omega)), ?_⟩
        have : (r + 4).toNat < 9 := by omega
        simp only [ofKey, this, if_true, Prod.mk.injEq, true_and]; omega
    have m2 : ∀ Y, (true, Y) ∈ (dtok par d :: ds.map (dtok par)).map keyT ↔
        Sing par w1 n1 w2 n2 Y := by
      intro Y
      rw [e, List.mem_map]
      constructor
      · rintro ⟨k, hk, h⟩
        unfold ofKey at h
        split at h
        · simp at h
        · simp only [Prod.mk.injEq, true_and] at h
          have := (mem k).1 hk
          unfold In3 at this
          exact ⟨k - 9, by omega, by omega⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨w + 9, (mem _).2 (by unfold In3; omega), ?_⟩
        have : ¬ w + 9 < 9 := by omega
        simp only [ofKey, this, if_false, Prod.mk.injEq, true_and]; omega
    have := blow hp (S' := S') (zone := zone) hl hE hT hc m1 (fun z h => hz z ((m2 z).1 h)) ?_
      (fun Y h => (hS1 Y h).trans (m2 Y).symm) hS2
    · rw [ha, hb] at this; exact this
    · rw [e]
      unfold List.Nodup
      rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ nd
      intro a b hab h
      apply hab
      unfold ofKey at h
      split at h <;> split at h <;> simp only [Prod.mk.injEq, reduceCtorEq, true_and, false_and] at h <;> omega

end K2C
