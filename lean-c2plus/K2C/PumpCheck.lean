import K2C.Pump
/-
  Part 6: checker for the hypotheses of the pumping lemma.
  A number is stored as `u`, `z = 2u - off`.
-/
namespace K2C

/-- data common to the paths of a family: period, height `h`, signs above and below `h` -/
structure PC where
  P : Nat
  h : Nat
  per : Nat
  low : Nat

/-- data of one path: tokens (base 1024), strands, height and strand of each class -/
structure PP where
  W : Nat
  R : List (List Nat)
  TH : Nat
  SD : Nat

def PC.sg (C : PC) (z : Int) : Bool :=
  if z.natAbs ≤ C.h then Nat.testBit C.low (z + 128).toNat else Nat.testBit C.per (cl C.P z)

def uz (off : Int) (u : Nat) : Int := 2 * (u : Int) - off

def firstD : List Int → Int | [] => 0 | a :: _ => a
def lastD : List Int → Int | [] => 0 | a :: l => lastT a l

def mkD (C : PC) (off : Int) (p : PP) : PD where
  P := C.P
  h := C.h
  nR := p.R.length
  th c := Nat.land (Nat.shiftRight p.TH (10 * c)) 1023
  sid c := Nat.land (Nat.shiftRight p.SD (5 * c)) 31
  R i := (p.R.getD i []).map (uz off)
  hd i := firstD ((p.R.getD i []).map (uz off))
  tl i := lastD ((p.R.getD i []).map (uz off))
  per c := Nat.testBit C.per c
  low z := Nat.testBit C.low (z + 128).toNat

theorem mkD_sg (C : PC) (off : Int) (p : PP) : (mkD C off p).sg = C.sg := rfl

def ndB : List Int → Bool
  | [] => true
  | a :: l => l.all (fun b => b != a) && ndB l

theorem ndB_spec : ∀ l, ndB l = true → l.Nodup
  | [], _ => by simp
  | a :: l, h => by
    simp only [ndB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact List.nodup_cons.2 ⟨fun ha => h.1 a ha rfl, ndB_spec l h.2⟩

def seB (par ex A B z : Int) : Bool :=
  decide (-A ≤ z) && decide (z ≤ B) && (z % 2 == par) && (decide (z < -ex) || decide (ex < z))

section
variable (D : PD)

def rsB (x y : Int) : Bool :=
  (decide (0 < x) != decide (0 < y)) && isSq (x + y) && (D.per (cl D.P x) != D.per (cl D.P y))

def strB (l : List Int) : Bool := match l with
  | [] => false
  | a :: t => chain (rsB D) a t && decide (0 < a) && !decide (0 < lastT a t) &&
      isSq (lastT a t + (a - 2 * D.P)) && (D.per (cl D.P (lastT a t)) != D.per (cl D.P a))

def goodB (par ex A B : Int) : Bool :=
  decide (1 ≤ D.P) && decide (0 ≤ A) && decide (0 ≤ B) && decide (ex ≤ D.h) &&
  ((List.range (2 * D.P)).all fun c => decide (D.h < D.th c) && decide (D.sid c < D.nR) &&
    (D.R (D.sid c)).any fun x => cl D.P x == c) &&
  ((List.range D.nR).all fun i => ndB (D.R i) && strB D (D.R i) &&
    (D.R i).all fun x => (x.natAbs == D.th (cl D.P x)) && (D.sid (cl D.P x) == i) && seB par ex A B x)
end

theorem bne_not {a b : Bool} (h : (a != b) = true) : a = !b := by
  revert h; cases a <;> cases b <;> simp

theorem goodB_spec {C : PC} {off : Int} {p : PP} {par ex A B : Int}
    (h : goodB (mkD C off p) par ex A B = true) : (mkD C off p).Good par ex A B := by
  simp only [goodB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hP, hA⟩, hB⟩, hex⟩, h1⟩, h2⟩ := h
  have str : ∀ i, i < (mkD C off p).nR → ∃ a t, (mkD C off p).R i = a :: t ∧
      (mkD C off p).hd i = a ∧ (mkD C off p).tl i = lastT a t ∧
      strB (mkD C off p) (a :: t) = true := by
    intro i hi
    have := (h2 i hi).1.2
    cases e : (mkD C off p).R i with
    | nil => rw [e] at this; simp [strB] at this
    | cons a t =>
      rw [e] at this
      refine ⟨a, t, rfl, ?_, ?_, this⟩
      · show firstD ((mkD C off p).R i) = a; rw [e]; rfl
      · show lastD ((mkD C off p).R i) = _; rw [e]; rfl
  refine ⟨hP, hA, hB, hex, fun c hc => (h1 c hc).1.1, ?_, ?_, fun i hi => ndB_spec _ (h2 i hi).1.1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi x hx
    have := (h2 i hi).2 x hx
    simp only [seB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨⟨a, b⟩, ⟨⟨c, d⟩, e⟩, f⟩ := this
    exact ⟨a, b, c, d, e, f⟩
  · intro c hc
    have := (h1 c hc)
    refine ⟨this.1.2, ?_⟩
    obtain ⟨x, hx, e⟩ := List.any_eq_true.1 this.2
    exact ⟨x, hx, eq_of_beq e⟩
  all_goals
    intro i hi
    obtain ⟨a, t, e, ha, ht, hs⟩ := str i hi
    simp only [strB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hs
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hs
  · rw [e, ha, ht]
    have := glue_walk (R := (mkD C off p).RS) (L := fun x => [x]) (i := id) (o := id)
      (J := rsB (mkD C off p)) t a c1 ?_ (fun u _ => .one u)
    · simpa using this
    · intro x _ y _ h
      simp only [rsB, Bool.and_eq_true] at h
      refine ⟨?_, isSq_spec h.1.2, bne_not h.2⟩
      have := h.1.1
      by_cases p : 0 < x <;> by_cases q : 0 < y <;> simp [p, q] at this ⊢
  · rw [ha]; exact c2
  · rw [ht]; exact c3
  · rw [ha, ht]; exact isSq_spec c4
  · rw [ha, ht]; exact bne_not c5

/-! ### tokens -/

def digs' : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, W => W % 1024 :: digs' n (W / 1024)
theorem digs'_length : ∀ n P, (digs' n P).length = n
  | 0, _ => rfl
  | n + 1, P => by simp [digs', digs'_length n]

def ptok (off : Int) (d : Nat) : PTok := if d < 64 then .b (d / 2) (d % 2 == 1) else .e (uz off (d - 64))
def kN (d : Nat) : Nat := if d < 64 then d / 2 else d - 32
def ofK (off : Int) (k : Nat) : Bool × Int := if k < 32 then (false, (k : Int)) else (true, uz off (k - 32))

theorem keyP_ptok (off : Int) (d : Nat) : keyP (ptok off d) = ofK off (kN d) := by
  unfold ptok kN ofK
  by_cases h : d < 64
  · have : d / 2 < 32 := by omega
    simp [h, this, keyP]
  · have : ¬ d - 32 < 32 := by omega
    have e : d - 32 - 32 = d - 64 := by omega
    simp [h, this, keyP, e]

def maskP : List Nat → Nat
  | [] => 0
  | t :: l => maskP l ||| 1 <<< kN t

theorem maskP_bit : ∀ (l : List Nat) (i : Nat), (maskP l).testBit i = true → i ∈ l.map kN
  | [], i, h => by simp [maskP] at h
  | t :: l, i, h => by
    rw [maskP, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | h
    · exact List.mem_map.2 (by
        obtain ⟨a, b, c⟩ := List.mem_map.1 (maskP_bit l i h); exact ⟨a, by simp [b], c⟩)
    · simp [h]

/-- all checks for one path on `[-A,B]` minus `[-ex,ex]`, whose numbers are `u ∈ [a1,a1+n1) ∪ [a2,a2+n2)` -/
def chkPP (C : PC) (off par ex A B : Int) (a1 n1 a2 n2 : Nat) (a b : Int) (p : PP) : Bool :=
  goodB (mkD C off p) par ex A B && decide (p.R.length ≤ 32) &&
  match digs' (p.R.length + n1 + n2) p.W with
  | [] => false
  | d :: ds => (maskP (d :: ds) == rm3 0 p.R.length (32 + a1) n1 (32 + a2) n2) &&
    chain (mkD C off p).J (ptok off d) (ds.map (ptok off)) &&
    (let e := (mkD C off p).pin (ptok off d); e.1 == a && e.2.1 == 0) &&
    (let e := (mkD C off p).pout (lastT (ptok off d) (ds.map (ptok off))); e.1 == b && e.2.1 == 0)

theorem chkPP_spec {C : PC} {off par ex A B : Int} {a1 n1 a2 n2 : Nat} {a b : Int} {p : PP}
    (h : chkPP C off par ex A B a1 n1 a2 n2 a b p = true) (h12 : a1 + n1 ≤ a2)
    (hr : ∀ z, SE par ex A B z ↔ ∃ u : Nat, ((a1 ≤ u ∧ u < a1 + n1) ∨ (a2 ≤ u ∧ u < a2 + n2)) ∧
      z = 2 * (u : Int) - off) (T : Nat) (hT : 1 ≤ T) :
    Path true C.sg (SE par ex (A + ((2 * C.P * T : Nat) : Int)) (B + ((2 * C.P * T : Nat) : Int))) a b := by
  unfold chkPP at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hg, hR⟩, h⟩ := h
  split at h
  · simp at h
  · rename_i d ds hd
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hm, hc⟩, ha, ha0⟩, hb, hb0⟩ := h
    have hlen : ((d :: ds).map kN).length = p.R.length + n1 + n2 := by
      rw [List.length_map, ← hd, digs'_length]
    obtain ⟨nd, mem⟩ := cov3 (maskP_bit (d :: ds)) hm hlen (by omega) (by omega)
    have e : (ptok off d :: ds.map (ptok off)).map keyP = ((d :: ds).map kN).map (ofK off) := by
      rw [← List.map_cons (f := ptok off), List.map_map, List.map_map]
      exact List.map_congr_left (fun t _ => keyP_ptok off t)
    have := PD.pump (goodB_spec hg) hc ?_ ?_ ?_ T hT
    · rw [mkD_sg] at this
      have va : (mkD C off p).val T ((mkD C off p).pin (ptok off d)) = a := by
        unfold PD.val; rw [ha, ha0]; simp
      have vb : (mkD C off p).val T ((mkD C off p).pout (lastT (ptok off d) (ds.map (ptok off)))) = b := by
        unfold PD.val; rw [hb, hb0]; simp
      rw [va, vb] at this; exact this
    · rw [e]
      unfold List.Nodup
      rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ nd
      intro a b hab h
      apply hab
      unfold ofK uz at h
      split at h <;> split at h <;> simp only [Prod.mk.injEq, reduceCtorEq, true_and, false_and] at h <;> omega
    · intro z
      rw [e, List.mem_map, hr]
      constructor
      · rintro ⟨k, hk, h⟩
        have := (mem k).1 hk
        unfold In3 at this
        unfold ofK uz at h
        split at h
        · simp at h
        · simp only [Prod.mk.injEq, true_and] at h
          exact ⟨k - 32, by omega, by omega⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u + 32, (mem _).2 (by unfold In3; omega), ?_⟩
        have : ¬ u + 32 < 32 := by omega
        simp only [ofK, uz, this, if_false, Prod.mk.injEq, true_and]; omega
    · intro i
      rw [e, List.mem_map]
      show _ ↔ i < p.R.length
      constructor
      · rintro ⟨k, hk, h⟩
        have := (mem k).1 hk
        unfold In3 at this
        unfold ofK at h
        split at h
        · simp only [Prod.mk.injEq, true_and] at h; omega
        · simp at h
      · intro h
        refine ⟨i, (mem _).2 (.inl (by omega)), ?_⟩
        have : i < 32 := by omega
        simp only [ofK, this, if_true]

/-! ### `H` for a whole residue class -/

structure PQ where
  C : PC
  c : Nat
  p00 : PP
  p10 : PP
  p01 : PP
  p11 : PP

def okPQ1 (pn A B : Nat) (q : PQ) (i j : Bool) (p : PP) : Bool :=
  chkPP q.C (A + 2 : Nat) pn (2 + pn) (A + b2 i) (B + b2 j) (1 - i.toNat)
    ((A - pn) / 2 - (1 - i.toNat)) ((A + pn) / 2 + 3) ((A + B) / 2 + 2 + j.toNat - ((A + pn) / 2 + 3))
    (tend pn (cty q.c i j)).1.1 (tend pn (cty q.c i j)).2.1 p

def okPQ (pn A B : Nat) (q : PQ) : Bool :=
  okSgn pn q.C.sg && decide (q.C.h < A + 2) && decide (q.C.h < B + 2) &&
  (Nat.testBit q.C.per (cl q.C.P (-(A : Int) - 2)) == csm q.c) &&
  (Nat.testBit q.C.per (cl q.C.P ((B : Int) + 2)) == csp q.c) &&
  okPQ1 pn A B q false false q.p00 && okPQ1 pn A B q true false q.p10 &&
  okPQ1 pn A B q false true q.p01 && okPQ1 pn A B q true true q.p11

theorem okPQ_spec {pn A B : Nat} {q : PQ} (h : okPQ pn A B q = true) (hA : A % 2 = pn) (hB : B % 2 = pn)
    (hA2 : 2 + pn ≤ A) (hB2 : 2 + pn ≤ B) (T : Nat) (hT : 1 ≤ T) :
    H pn ((A + 2 * q.C.P * T : Nat) : Int) ((B + 2 * q.C.P * T : Nat) : Int) := by
  simp only [okPQ, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hA3⟩, hB3⟩, h1⟩, h2⟩, k1⟩, k2⟩, k3⟩, k4⟩ := h
  have k : ∀ i j, ∃ p, okPQ1 pn A B q i j p = true := by
    intro i j; cases i <;> cases j
    · exact ⟨_, k1⟩
    · exact ⟨_, k3⟩
    · exact ⟨_, k2⟩
    · exact ⟨_, k4⟩
  have high : ∀ z : Int, q.C.h < z.natAbs →
      q.C.sg (so ((2 * q.C.P * T : Nat) : Int) z) = Nat.testBit q.C.per (cl q.C.P z) := by
    intro z hz
    have := so_abs (z := z) (q := ((2 * q.C.P * T : Nat) : Int)) (by omega)
    unfold PC.sg; rw [if_neg (by omega), cl_so]
  refine ⟨q.C.sg, q.c, ?_, ?_, ?_, ?_⟩
  · simp only [okSgn, Bool.and_eq_true, Bool.not_eq_true'] at h0
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h0
    exact ⟨a, b, c, d⟩
  · have := high (-(A : Int) - 2) (by omega)
    rw [h1] at this
    have e : so ((2 * q.C.P * T : Nat) : Int) (-(A : Int) - 2) = -((A + 2 * q.C.P * T : Nat) : Int) - 2 := by
      unfold so; rw [if_neg (by omega)]; omega
    rw [e] at this; exact this
  · have := high ((B : Int) + 2) (by omega)
    rw [h2] at this
    have e : so ((2 * q.C.P * T : Nat) : Int) ((B : Int) + 2) = ((B + 2 * q.C.P * T : Nat) : Int) + 2 := by
      unfold so; rw [if_pos (by omega)]; omega
    rw [e] at this; exact this
  · intro i j
    obtain ⟨p, hp⟩ := k i j
    have hi : b2 i = 2 * (i.toNat : Int) ∧ i.toNat ≤ 1 := by cases i <;> decide
    have hj : b2 j = 2 * (j.toNat : Int) ∧ j.toNat ≤ 1 := by cases j <;> decide
    have := chkPP_spec hp (by omega) ?_ T hT
    · refine this.congr (fun z => ?_)
      unfold SE SH
      constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨by omega, by omega, c, d⟩
    · intro z
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨((z + ((A + 2 : Nat) : Int)) / 2).toNat, by omega, by omega⟩
      · rintro ⟨u, hu, rfl⟩
        unfold SE; omega

/-! ### plain paths on the whole interval -/

/-- `[-A, B]` has a path -/
def Ord (A B : Int) : Prop := ∃ f σ a b, Path f σ (fun z => -A ≤ z ∧ z ≤ B ∧ (z - A) % 2 = 0) a b

def okPl (A B : Nat) (C : PC) (a b : Int) (p : PP) : Bool :=
  chkPP C (A + 2 : Nat) (A % 2 : Nat) (-1) A B 1 ((A + B) / 2 + 1) ((A + B) / 2 + 2) 0 a b p

theorem okPl_spec {A B : Nat} {C : PC} {a b : Int} {p : PP} (h : okPl A B C a b p = true)
    (hAB : A % 2 = B % 2) (T : Nat) (hT : 1 ≤ T) :
    Ord ((A + 2 * C.P * T : Nat) : Int) ((B + 2 * C.P * T : Nat) : Int) := by
  have d1 : 2 * C.P * T = 2 * (C.P * T) := Nat.mul_assoc _ _ _
  refine ⟨_, _, _, _, (chkPP_spec h (by omega) ?_ T hT).congr (fun z => ?_)⟩
  · intro z
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨((z + ((A + 2 : Nat) : Int)) / 2).toNat, by omega, by omega⟩
    · rintro ⟨u, hu, rfl⟩
      unfold SE; omega
  · unfold SE; constructor
    · rintro ⟨a, b, c, d⟩; refine ⟨?_, ?_, ?_⟩ <;> omega
    · rintro ⟨a, b, c⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end K2C
