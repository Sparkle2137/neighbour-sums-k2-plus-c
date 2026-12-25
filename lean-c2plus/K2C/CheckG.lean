import K2C.Check
import K2C.PumpCheck
/-
  Part 7: checkers for `G`, for plain paths on the whole interval, and for lists of such data.
-/
namespace K2C

/-! ### two paths for `G`; here `z = 2x - pn` -/

def fullG (pn B : Nat) (j : Bool) : Nat :=
  rm3 (4 + pn) ((B + pn) / 2 + j.toNat - (3 + pn)) (4 + pn + ((B + pn) / 2 + j.toNat - (3 + pn))) 0
    (4 + pn + ((B + pn) / 2 + j.toNat - (3 + pn)) + 0) 0
def eG (pn : Nat) (odd : Bool) : Nat := if odd then 5 + 3 * pn else 6 + pn

def runG (pn B : Nat) (j : Bool) (fin : Nat → Nat → Nat → Nat → Bool) (K : Nat) : Bool :=
  frc ((B + pn) / 2 + j.toNat - (4 + pn)) fun n => frc (4 + pn) fun x => run pn fin n K x 0 0

def sgG (pn B : Nat) (c : Bool) (pos : Nat) : Bool :=
  Nat.testBit pos (4 + pn) && !Nat.testBit pos (6 + pn) && Nat.testBit pos (5 + 3 * pn) &&
  (Nat.testBit pos ((B + 2 + pn) / 2) == c)

def chkG (pn B D : Nat) : Bool :=
  let c := Nat.testBit D 0
  runG pn B true (fun K x P Q => frc (cond (c == true) P Q) fun pos =>
    sgG pn B c pos && (fok pos (c == true) (eG pn (c == true)) (fullG pn B true) x P Q &&
      frc K (runG pn B false (fun _ x P Q =>
        fok pos (c == false) (eG pn (c == false)) (fullG pn B false) x P Q)))) (Nat.shiftRight D 1)

theorem runG_path {pn B : Nat} {j c : Bool} (hB : B % 2 = pn) (hB2 : 20 ≤ B)
    {fin : Nat → Nat → Nat → Nat → Bool} {K : Nat} (h : runG pn B j fin K = true) :
    ∃ K' z P Q, fin K' z P Q = true ∧ ∀ pos,
      fok pos (c == j) (eG pn (c == j)) (fullG pn B j) z P Q = true →
      Path true (fun Y => pos.testBit ((Y + (pn : Int)) / 2).toNat) (SG pn (B + b2 j))
        (tG pn (c == j)).1.1 (tG pn (c == j)).2.1 := by
  unfold runG at h
  rw [frc_eq, frc_eq] at h
  obtain ⟨K', z, P, Q, l, hf, hl, _, hm, hs⟩ := run_spec _ _ _ _ _ h
  refine ⟨K', z, P, Q, hf, fun pos hp => ?_⟩
  have hj : b2 j = 2 * (j.toNat : Int) ∧ j.toNat ≤ 1 := by cases j <;> decide
  have := run_path (S := SG pn (B + b2 j)) hp hl (by omega) (by omega) (by omega) hm hs ?_
  · have e1 : 2 * ((4 + pn : Nat) : Int) - (pn : Int) = (tG pn (c == j)).1.1 := by
      unfold tG; split <;> simp only <;> omega
    have e2 : 2 * ((eG pn (c == j) : Nat) : Int) - (pn : Int) = (tG pn (c == j)).2.1 := by
      unfold tG eG; split <;> simp only <;> omega
    rw [← e1, ← e2]; exact this
  · intro Y
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨((Y + (pn : Int)) / 2).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      unfold SG; omega

theorem chkG_sound {pn B D : Nat} (hB : B % 2 = pn) (hB2 : 20 ≤ B) (h : chkG pn B D = true) :
    G pn B := by
  unfold chkG at h
  simp only at h
  generalize Nat.testBit D 0 = c at h
  obtain ⟨K1, z, P, Q, hf, p1⟩ := runG_path (c := c) hB hB2 h
  rw [frc_eq, Bool.and_eq_true, Bool.and_eq_true, frc_eq] at hf
  obtain ⟨hs, hf1, h⟩ := hf
  generalize (bif c == true then P else Q) = pos at *
  have q1 := p1 pos hf1
  obtain ⟨_, _, _, _, hf2, p2⟩ := runG_path (c := c) hB hB2 h
  have q2 := p2 pos hf2
  simp only [sgG, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := hs
  have tr : ∀ (Y : Int) (i : Nat) (b : Bool), pos.testBit i = b → Y = 2 * (i : Int) - (pn : Int) →
      pos.testBit ((Y + (pn : Int)) / 2).toNat = b := by
    intro Y i b h e
    have : ((Y + (pn : Int)) / 2).toNat = i := by omega
    rw [this, h]
  refine ⟨fun Y => pos.testBit ((Y + (pn : Int)) / 2).toNat, c, ⟨tr (8 + pn) _ _ s1 (by omega),
    tr (12 + pn) _ _ s2 (by omega), tr (10 + 5 * pn) _ _ s3 (by omega)⟩,
    tr (B + 2) _ _ s4 (by omega), ?_⟩
  intro j; cases j <;> assumption

/-! ### plain paths; here `z = 2x - (A+2)` -/

/-- `D`: first number (10 bits), then the digits -/
def chkP (A B D : Nat) : Bool :=
  frc (Nat.land D 1023) fun x0 => frc ((A + B) / 2) fun n =>
  run (A + 2) (fun _ x P Q => frc P fun pos => fok pos true x
    (rm3 1 ((A + B) / 2 + 1) ((A + B) / 2 + 2) 0 ((A + B) / 2 + 2 + 0) 0) x P Q) n
    (Nat.shiftRight D 10) x0 0 0

theorem chkP_sound {A B D : Nat} (hAB : A % 2 = B % 2) (h : chkP A B D = true) : Ord A B := by
  unfold chkP at h
  rw [frc_eq, frc_eq] at h
  obtain ⟨K', z, P, Q, l, hf, hl, _, hm, hs⟩ := run_spec _ _ _ _ _ h
  rw [frc_eq] at hf
  refine ⟨_, _, _, _, run_path hf hl (by omega) (by omega) (by omega) hm hs ?_⟩
  intro Y
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨((Y + ((A + 2 : Nat) : Int)) / 2).toNat, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    omega

/-! ### lists -/

/-- consecutive `B`'s -/
def colQ (pn A : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | B, D :: L => chkQ pn A B D && colQ pn A (B + 2) L

/-- a block of the base: `(A, B0, B1)` says `H(A,B)` for `B0 ≤ B < B1` -/
def Seg (s : Nat × Nat × Nat) : Prop :=
  ∀ B, s.2.1 ≤ B → B < s.2.2 → B % 2 = s.1 % 2 → H (s.1 % 2 : Nat) s.1 B

theorem colQ_spec {pn A : Nat} (hA : A % 2 = pn) (hA2 : 2 + pn ≤ A) : ∀ (L : List Nat) (B0 : Nat),
    B0 % 2 = pn → 10 + pn ≤ B0 → colQ pn A B0 L = true →
    ∀ B, B0 ≤ B → B < B0 + 2 * L.length → B % 2 = pn → H pn A B
  | [], B0, _, _, _, B, h1, h2, _ => by simp at h2; omega
  | D :: L, B0, h0, h10, h, B, h1, h2, h3 => by
    simp only [colQ, Bool.and_eq_true] at h
    by_cases e : B = B0
    · subst e; exact chkQ_sound hA h0 hA2 h10 h.1
    · exact colQ_spec hA hA2 L (B0 + 2) (by omega) (by omega) h.2 B (by omega)
        (by simp at h2; omega) h3

/-- how the generated files state their result -/
theorem seg_of {pn A B0 B1 : Nat} {L : List Nat} (h : colQ pn A B0 L = true)
    (hs : (decide (A % 2 = pn) && decide (2 + pn ≤ A) && decide (B0 % 2 = pn) && decide (10 + pn ≤ B0) &&
      decide (B1 = B0 + 2 * L.length)) = true) : Seg (A, B0, B1) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := hs
  intro B h1 h2 h3
  have := colQ_spec a b L B0 c d h B h1 (by simp only at h2; omega) (by simp only at h3; omega)
  simp only; rw [a]; exact this

theorem allS_nil : ∀ s ∈ ([] : List (Nat × Nat × Nat)), Seg s := by simp
theorem allS_cons {a : Nat × Nat × Nat} {L : List (Nat × Nat × Nat)} (h : Seg a)
    (h' : ∀ s ∈ L, Seg s) : ∀ s ∈ a :: L, Seg s := by
  intro s hs
  rcases List.mem_cons.1 hs with e | hs
  · subst e; exact h
  · exact h' s hs
theorem allS_app {L M : List (Nat × Nat × Nat)} (h : ∀ s ∈ L, Seg s) (h' : ∀ s ∈ M, Seg s) :
    ∀ s ∈ L ++ M, Seg s := by
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · exact h s hs
  · exact h' s hs

def colG (pn : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | B, D :: L => chkG pn B D && colG pn (B + 2) L

theorem colG_spec {pn : Nat} : ∀ (L : List Nat) (B0 : Nat), B0 % 2 = pn → 20 ≤ B0 →
    colG pn B0 L = true → ∀ B, B0 ≤ B → B < B0 + 2 * L.length → B % 2 = pn → G pn B
  | [], B0, _, _, _, B, h1, h2, _ => by simp at h2; omega
  | D :: L, B0, h0, h10, h, B, h1, h2, h3 => by
    simp only [colG, Bool.and_eq_true] at h
    by_cases e : B = B0
    · subst e; exact chkG_sound h0 h10 h.1
    · exact colG_spec L (B0 + 2) (by omega) (by omega) h.2 B (by omega) (by simp at h2; omega) h3

def allP : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (A, B, D) :: L => (A % 2 == B % 2) && chkP A B D && allP L
theorem allP_spec : ∀ (L : List (Nat × Nat × Nat)), allP L = true → ∀ s ∈ L, Ord s.1 s.2.1
  | [], _, s, hs => by simp at hs
  | (A, B, D) :: L, h, s, hs => by
    simp only [allP, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.1 hs with e | hs
    · subst e; exact chkP_sound h.1.1 h.1.2
    · exact allP_spec L h.2 s hs

/-- pumping families: `q`'s for `A = 2(j0+i)+pn`, `B = A+2m` -/
def famQ (pn m P : Nat) : Nat → List PQ → Bool
  | _, [] => true
  | j, q :: L => (q.C.P == P) && okPQ pn (2 * j + pn) (2 * j + pn + 2 * m) q && famQ pn m P (j + 1) L

theorem famQ_spec {pn m P : Nat} (hp : pn ≤ 1) (hP : 1 ≤ P) : ∀ (L : List PQ) (j0 : Nat), 2 ≤ j0 →
    famQ pn m P j0 L = true → ∀ i, i < L.length → ∀ T, 1 ≤ T →
    H pn ((2 * (j0 + i + P * T) + pn : Nat) : Int) ((2 * (j0 + i + P * T) + pn + 2 * m : Nat) : Int)
  | [], _, _, _, i, hi, _, _ => by simp at hi
  | q :: L, j0, h2, h, i, hi, T, hT => by
    simp only [famQ, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero =>
      have := okPQ_spec h.1.2 (by omega) (by omega) (by omega) (by omega) T hT
      rw [h.1.1, Nat.mul_assoc] at this
      have e1 : 2 * (j0 + 0 + P * T) + pn = 2 * j0 + pn + 2 * (P * T) := by omega
      rw [e1]
      have e3 : 2 * j0 + pn + 2 * (P * T) + 2 * m = 2 * j0 + pn + 2 * m + 2 * (P * T) := by omega
      rw [e3]; exact this
    | succ i =>
      have := famQ_spec hp hP L (j0 + 1) (by omega) h.2 i (by simpa using hi) T hT
      have e : j0 + 1 + i + P * T = j0 + (i + 1) + P * T := by omega
      rw [e] at this; exact this

theorem famQ_cons {pn m P j : Nat} {q : PQ} {L : List PQ} (h : famQ pn m P j [q] = true)
    (h' : famQ pn m P (j + 1) L = true) : famQ pn m P j (q :: L) = true := by
  simp only [famQ, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h'⟩

/-- all large `A` for one `m` -/
theorem fam_all {pn m P j0 : Nat} {L : List PQ} (h : famQ pn m P j0 L = true)
    (hs : (decide (pn ≤ 1) && decide (1 ≤ P) && decide (2 ≤ j0) && decide (L.length = P)) = true) :
    ∀ A : Nat, A % 2 = pn → 2 * (j0 + P) ≤ A → H pn A ((A + 2 * m : Nat) : Int) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hs
  intro A hA h1
  have hi := Nat.mod_lt (A / 2 - j0) b
  have e := Nat.div_add_mod (A / 2 - j0) P
  have hT : 1 ≤ (A / 2 - j0) / P := (Nat.le_div_iff_mul_le b).2 (by omega)
  have := famQ_spec a b L j0 c h ((A / 2 - j0) % P) (by omega) ((A / 2 - j0) / P) hT
  have e1 : 2 * (j0 + (A / 2 - j0) % P + P * ((A / 2 - j0) / P)) + pn = A := by omega
  rw [e1] at this; exact this

/-- the same for plain paths with `m = 2` -/
def famP : Nat → List (PC × Int × Int × PP) → Bool
  | _, [] => true
  | A, (C, a, b, p) :: L => (C.P == 4) && okPl A (A + 4) C a b p && famP (A + 1) L

theorem famP_spec : ∀ (L : List (PC × Int × Int × PP)) (A0 : Nat), famP A0 L = true →
    ∀ i, i < L.length → ∀ T, 1 ≤ T → Ord ((A0 + i + 8 * T : Nat) : Int) ((A0 + i + 8 * T + 4 : Nat) : Int)
  | [], _, _, i, hi, _, _ => by simp at hi
  | (C, a, b, p) :: L, A0, h, i, hi, T, hT => by
    simp only [famP, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero =>
      have := okPl_spec h.1.2 (by omega) T hT
      rw [h.1.1] at this
      have e : A0 + 4 + 2 * 4 * T = A0 + 0 + 8 * T + 4 := by omega
      rw [e] at this; exact this
    | succ i =>
      have := famP_spec L (A0 + 1) h.2 i (by simpa using hi) T hT
      have e : A0 + 1 + i + 8 * T = A0 + (i + 1) + 8 * T := by omega
      rw [e] at this; exact this

theorem famP_all {L : List (PC × Int × Int × PP)} {A0 : Nat} (h : famP A0 L = true)
    (hl : L.length = 8) (A : Nat) (hA : A0 + 8 ≤ A) : Ord A ((A + 4 : Nat) : Int) := by
  have := famP_spec L A0 h ((A - A0) % 8) (by omega) ((A - A0) / 8) (by omega)
  have e : A0 + (A - A0) % 8 + 8 * ((A - A0) / 8) = A := by omega
  rw [e] at this; exact this

end K2C
