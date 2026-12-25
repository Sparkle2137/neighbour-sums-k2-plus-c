import K2C.Step
/-
  Part 4: a checker for explicit paths that the kernel runs quickly.
  Here the numbers are natural: `z = 2 x - c`, neighbours satisfy `x + x' = k^2 + c`.
  A path is stored as base-32 digits `k`; the next number is `k^2 + c - x`.
-/
namespace K2C

/-- makes the kernel evaluate `x` before going on -/
def frc (x : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun n _ => f (Nat.succ n)) x
theorem frc_eq (x : Nat) (f : Nat → Bool) : frc x f = f x := by cases x <;> rfl

/-- walks along `n` steps, collecting visited numbers in two masks (by sign) -/
def run (c : Nat) (fin : Nat → Nat → Nat → Nat → Bool) (n : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun K x A B => fin K x (Nat.lor A (Nat.shiftLeft 1 x)) B)
    (fun _ ih K x A B => ih (Nat.shiftRight K 5)
      (Nat.sub (Nat.add (Nat.mul (Nat.land K 31) (Nat.land K 31)) c) x) B
      (Nat.lor A (Nat.shiftLeft 1 x))) n

def RN (c : Nat) (σ : Nat → Bool) (a b : Nat) : Prop := (∃ k, a + b = k * k + c) ∧ σ a = !σ b

theorem bit_or (A x i : Nat) :
    (Nat.lor A (Nat.shiftLeft 1 x)).testBit i = true ↔ A.testBit i = true ∨ i = x := by
  show (A ||| 1 <<< x).testBit i = true ↔ _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, @eq_comm _ x i]

theorem run_spec {c : Nat} {fin : Nat → Nat → Nat → Nat → Bool} : ∀ n K x A B,
    run c fin n K x A B = true →
    ∃ K' z P Q l, fin K' z P Q = true ∧ l.length = n + 1 ∧ x ∈ l ∧
      (∀ i, P.testBit i = true ∨ Q.testBit i = true →
        A.testBit i = true ∨ B.testBit i = true ∨ i ∈ l) ∧
      ∀ (σ : Nat → Bool) (b : Bool), (∀ i, P.testBit i = true → σ i = b) →
        (∀ i, Q.testBit i = true → σ i = !b) →
        (∀ i, A.testBit i = true → σ i = (if n % 2 = 0 then b else !b)) ∧
        (∀ i, B.testBit i = true → σ i = !(if n % 2 = 0 then b else !b)) ∧
        σ x = (if n % 2 = 0 then b else !b) ∧
        ((∀ y ∈ l, 1 ≤ y) → Walk (RN c σ) x z l)
  | 0, K, x, A, B, h => by
    refine ⟨K, x, _, _, [x], h, rfl, by simp, ?_, ?_⟩
    · intro i hi
      rw [bit_or] at hi
      rcases hi with (hi | hi) | hi
      · exact .inl hi
      · exact .inr (.inr (by simp [hi]))
      · exact .inr (.inl hi)
    · intro σ b hP hQ
      refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun _ => .one x⟩
      · simpa using hP i ((bit_or _ _ _).2 (.inl hi))
      · simpa using hQ i hi
      · simpa using hP x ((bit_or _ _ _).2 (.inr rfl))
  | n + 1, K, x, A, B, h => by
    obtain ⟨K', z, P, Q, l, hc, hl, hx', hm, hs⟩ := run_spec n _ _ _ _ h
    refine ⟨K', z, P, Q, x :: l, hc, by simp [hl], by simp, ?_, ?_⟩
    · intro i hi
      rcases hm i hi with h | h | h
      · exact .inr (.inl h)
      · rcases (bit_or _ _ _).1 h with h | h
        · exact .inl h
        · exact .inr (.inr (by simp [h]))
      · exact .inr (.inr (by simp [h]))
    · intro σ b hP hQ
      obtain ⟨sA, sB, sx, w⟩ := hs σ b hP hQ
      have flip : (!(if n % 2 = 0 then b else !b)) = (if (n + 1) % 2 = 0 then b else !b) := by
        rcases Nat.mod_two_eq_zero_or_one n with e | e
        · have : (n + 1) % 2 = 1 := by omega
          simp [e, this]
        · have : (n + 1) % 2 = 0 := by omega
          simp [e, this]
      have hx : σ x = (if (n + 1) % 2 = 0 then b else !b) := by
        rw [← flip]; exact sB x ((bit_or _ _ _).2 (.inr rfl))
      refine ⟨fun i hi => ?_, fun i hi => ?_, hx, fun hy => ?_⟩
      · rw [← flip]; exact sB i ((bit_or _ _ _).2 (.inl hi))
      · rw [← flip, Bool.not_not]; exact sA i hi
      · have h1 := hy _ (List.mem_cons_of_mem _ hx')
        refine .cons ⟨⟨Nat.land K 31, ?_⟩, ?_⟩ (w (fun y h => hy y (by simp [h])))
        · change 1 ≤ Nat.land K 31 * Nat.land K 31 + c - x at h1
          show x + (Nat.land K 31 * Nat.land K 31 + c - x) = _
          omega
        · rw [hx, sx, ← flip]

/-- final test of a run: last number, set of numbers, signs as in `pos` (`ls` = last sign) -/
def fok (pos : Nat) (ls : Bool) (xe full x P Q : Nat) : Bool :=
  Nat.beq x xe && (Nat.beq (Nat.lor P Q) full &&
    cond ls (Nat.beq (Nat.land P pos) P && Nat.beq (Nat.land Q pos) 0)
      (Nat.beq (Nat.land Q pos) Q && Nat.beq (Nat.land P pos) 0))

theorem land_self_spec {P pos : Nat} (h : Nat.beq (Nat.land P pos) P = true) :
    ∀ i, P.testBit i = true → pos.testBit i = true := by
  intro i hi
  have h : P &&& pos = P := Nat.eq_of_beq_eq_true h
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2

theorem land_zero_spec {P pos : Nat} (h : Nat.beq (Nat.land P pos) 0 = true) :
    ∀ i, P.testBit i = true → pos.testBit i = false := by
  intro i hi
  have h : P &&& pos = 0 := Nat.eq_of_beq_eq_true h
  have : (P &&& pos).testBit i = false := by rw [h]; simp
  rw [Nat.testBit_and, hi] at this; simpa using this

/-- a successful run gives a path -/
theorem run_path {c n x z P Q : Nat} {l : List Nat} {pos xe a1 n1 a2 n2 : Nat} {ls : Bool}
    (hf : fok pos ls xe (rm3 a1 n1 a2 n2 (a2 + n2) 0) z P Q = true) (hl : l.length = n + 1)
    (hn : n + 1 = n1 + n2) (h1 : 1 ≤ a1) (h2 : a1 + n1 ≤ a2)
    (hm : ∀ i, P.testBit i = true ∨ Q.testBit i = true →
        (0 : Nat).testBit i = true ∨ (0 : Nat).testBit i = true ∨ i ∈ l)
    (hs : ∀ (σ : Nat → Bool) (b : Bool), (∀ i, P.testBit i = true → σ i = b) →
        (∀ i, Q.testBit i = true → σ i = !b) →
        (∀ i, (0 : Nat).testBit i = true → σ i = (if n % 2 = 0 then b else !b)) ∧
        (∀ i, (0 : Nat).testBit i = true → σ i = !(if n % 2 = 0 then b else !b)) ∧
        σ x = (if n % 2 = 0 then b else !b) ∧
        ((∀ y ∈ l, 1 ≤ y) → Walk (RN c σ) x z l))
    {S : Int → Prop} (hS : ∀ Y, S Y ↔ ∃ i : Nat, ((a1 ≤ i ∧ i < a1 + n1) ∨ (a2 ≤ i ∧ i < a2 + n2)) ∧
      Y = 2 * (i : Int) - c) :
    Path true (fun Y => pos.testBit ((Y + c) / 2).toNat) S (2 * (x : Int) - c) (2 * (xe : Int) - c) := by
  simp only [fok, Bool.and_eq_true] at hf
  obtain ⟨hz, hu, hf⟩ := hf
  have hz : z = xe := Nat.eq_of_beq_eq_true hz
  have hu : P ||| Q = rm3 a1 n1 a2 n2 (a2 + n2) 0 := Nat.eq_of_beq_eq_true hu
  subst hz
  obtain ⟨nd, mem⟩ := cov3 (l := l) (M := P ||| Q) (fun i hi => by
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    simpa using hm i hi) hu (by omega) h2 (by omega)
  have pos1 : ∀ y ∈ l, 1 ≤ y := fun y hy => by
    have := (mem y).1 hy; unfold In3 at this; omega
  have w : Walk (RN c pos.testBit) x z l := by
    cases ls
    · simp only [cond, Bool.and_eq_true] at hf
      exact (hs pos.testBit false (land_zero_spec hf.2) (land_self_spec hf.1)).2.2.2 pos1
    · simp only [cond, Bool.and_eq_true] at hf
      exact (hs pos.testBit true (land_self_spec hf.1) (land_zero_spec hf.2)).2.2.2 pos1
  have back : ∀ i : Nat, ((2 * (i : Int) - c + c) / 2).toNat = i := by intro i; omega
  refine ⟨l.map (fun i : Nat => 2 * (i : Int) - c), ?_, ?_, ?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h e => h (by omega)) nd
  · intro Y
    rw [hS, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by have := (mem i).1 hi; unfold In3 at this; omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, (mem i).2 (by unfold In3; omega), rfl⟩
  · refine w.map (S := Rel true _) (fun i : Nat => 2 * (i : Int) - c) ?_
    rintro a b _ _ ⟨⟨k, hk⟩, hs⟩
    refine ⟨⟨k, ?_⟩, fun _ => ?_⟩
    · show 2 * (a : Int) - c + (2 * (b : Int) - c) = 2 * ((k * k : Nat) : Int)
      omega
    · simp only [back]; exact hs

/-! ### four paths for `H` -/


/-- first and last number of a path of type `e`, `z = 2x - (A+4)` -/
def ea (pn A e : Nat) : Nat := Nat.div (Nat.add A (Nat.add (match e with | 0 => 8 | 1 => 8 | _ => 14) pn)) 2
def eb (pn A e : Nat) : Nat :=
  Nat.div (match e with
    | 0 => Nat.add A (Nat.add 14 pn)
    | 1 => Nat.add A (Nat.add 10 (Nat.mul 3 pn))
    | _ => Nat.sub (Nat.add A 12) pn) 2
def els : Nat → Bool | 1 => true | _ => false

/-- mask of `[-A-2i, B+2j]` without core -/
def fullH (pn A B : Nat) (i j : Bool) : Nat :=
  rm3 (2 - i.toNat) ((A + 2 - pn) / 2 - 2 + i.toNat) ((A + 8 + pn) / 2)
    ((A + B + 6) / 2 + j.toNat - (A + 8 + pn) / 2)
    ((A + 8 + pn) / 2 + ((A + B + 6) / 2 + j.toNat - (A + 8 + pn) / 2)) 0
def lenH (pn A B : Nat) (i j : Bool) : Nat :=
  ((A + 2 - pn) / 2 - 2 + i.toNat) + ((A + B + 6) / 2 + j.toNat - (A + 8 + pn) / 2) - 1

def runH (pn A B c : Nat) (i j : Bool) (fin : Nat → Nat → Nat → Nat → Bool) (K : Nat) : Bool :=
  frc (lenH pn A B i j) fun n => frc (ea pn A (cty c i j)) fun x => run (Nat.add A 4) fin n K x 0 0

theorem runH_eq (pn A B c : Nat) (i j : Bool) (fin : Nat → Nat → Nat → Nat → Bool) (K : Nat) :
    runH pn A B c i j fin K = run (Nat.add A 4) fin (lenH pn A B i j) K (ea pn A (cty c i j)) 0 0 := by
  unfold runH; rw [frc_eq, frc_eq]

def finH (pn A B c : Nat) (i j : Bool) (pos : Nat) (next : Nat → Bool) (K x P Q : Nat) : Bool :=
  fok pos (els (cty c i j)) (eb pn A (cty c i j)) (fullH pn A B i j) x P Q && frc K next

/-- signs of the ends and of `-A-2`, `B+2` -/
def sgH (pn A B c pos : Nat) : Bool :=
  Nat.testBit pos ((A + 8 + pn) / 2) && Nat.testBit pos ((A + 10 + 3 * pn) / 2) &&
  !Nat.testBit pos ((A + 14 + pn) / 2) && !Nat.testBit pos ((A + 12 - pn) / 2) &&
  (Nat.testBit pos 1 == csm c) && (Nat.testBit pos ((A + B + 6) / 2) == csp c)

/-- `D`: class (2 bits) and the digits of the four paths -/
def chkQ (pn A B D : Nat) : Bool :=
  frc (Nat.land D 3) fun c =>
  runH pn A B c true true (fun K x P Q =>
    frc (cond (els (cty c true true)) P Q) fun pos =>
      sgH pn A B c pos &&
      finH pn A B c true true pos (runH pn A B c false false
        (finH pn A B c false false pos (runH pn A B c true false
          (finH pn A B c true false pos (runH pn A B c false true
            (finH pn A B c false true pos fun _ => true)))))) K x P Q) (Nat.shiftRight D 2)

theorem finH_path {pn A B c : Nat} {i j : Bool} {pos : Nat} {next : Nat → Bool} {K : Nat}
    (hA : A % 2 = pn) (hB : B % 2 = pn) (hA2 : 2 + pn ≤ A) (hB2 : 10 + pn ≤ B)
    {fin : Nat → Nat → Nat → Nat → Bool}
    (hfin : ∀ K x P Q, fin K x P Q = true → finH pn A B c i j pos next K x P Q = true)
    (h : runH pn A B c i j fin K = true) :
    Path true (fun Y => pos.testBit ((Y + ((A + 4 : Nat) : Int)) / 2).toNat)
      (SH pn (A + b2 i) (B + b2 j)) (tend pn (cty c i j)).1.1 (tend pn (cty c i j)).2.1 ∧
    ∃ K, next K = true := by
  unfold runH at h
  rw [frc_eq, frc_eq] at h
  obtain ⟨K', z, P, Q, l, hf, hl, _, hm, hs⟩ := run_spec _ _ _ _ _ h
  have hf := hfin _ _ _ _ hf
  unfold finH at hf
  rw [Bool.and_eq_true, frc_eq] at hf
  refine ⟨?_, _, hf.2⟩
  have hi : b2 i = 2 * (i.toNat : Int) ∧ i.toNat ≤ 1 := by cases i <;> decide
  have hj : b2 j = 2 * (j.toNat : Int) ∧ j.toNat ≤ 1 := by cases j <;> decide
  have := run_path (c := A + 4) (S := SH pn (A + b2 i) (B + b2 j)) hf.1 hl (by unfold lenH; omega)
    (by omega) (by omega) hm hs ?_
  · have e1 : 2 * ((ea pn A (cty c i j) : Nat) : Int) - ((A + 4 : Nat) : Int) =
        (tend pn (cty c i j)).1.1 := by
      generalize cty c i j = e
      match e with
      | 0 => show 2 * (((A + (8 + pn)) / 2 : Nat) : Int) - _ = 4 + (pn : Int); omega
      | 1 => show 2 * (((A + (8 + pn)) / 2 : Nat) : Int) - _ = 4 + (pn : Int); omega
      | _ + 2 => show 2 * (((A + (14 + pn)) / 2 : Nat) : Int) - _ = 10 + (pn : Int); omega
    have e2 : 2 * ((eb pn A (cty c i j) : Nat) : Int) - ((A + 4 : Nat) : Int) =
        (tend pn (cty c i j)).2.1 := by
      generalize cty c i j = e
      match e with
      | 0 => show 2 * (((A + (14 + pn)) / 2 : Nat) : Int) - _ = 10 + (pn : Int); omega
      | 1 => show 2 * (((A + (10 + 3 * pn)) / 2 : Nat) : Int) - _ = 6 + 3 * (pn : Int); omega
      | _ + 2 => show 2 * (((A + 12 - pn) / 2 : Nat) : Int) - _ = 8 - (pn : Int); omega
    rw [← e1, ← e2]; exact this
  · intro Y
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨((Y + ((A + 4 : Nat) : Int)) / 2).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      unfold SH; omega

theorem chkQ_sound {pn A B D : Nat} (hA : A % 2 = pn) (hB : B % 2 = pn)
    (hA2 : 2 + pn ≤ A) (hB2 : 10 + pn ≤ B) (h : chkQ pn A B D = true) : H pn A B := by
  unfold chkQ at h
  rw [frc_eq] at h
  generalize Nat.land D 3 = c at h
  generalize Nat.shiftRight D 2 = K at h
  -- the first run fixes `pos`
  have first : ∃ pos, sgH pn A B c pos = true ∧ runH pn A B c true true (fun K x P Q =>
      finH pn A B c true true pos (runH pn A B c false false
        (finH pn A B c false false pos (runH pn A B c true false
          (finH pn A B c true false pos (runH pn A B c false true
            (finH pn A B c false true pos fun _ => true)))))) K x P Q) K = true := by
    rw [runH_eq] at h
    -- replay the run with the value of `pos` it ends with
    have key : ∀ (g : Nat → Nat → Nat → Bool) (f : Nat → Nat → Nat → Nat → Nat → Bool) (m : Nat → Nat → Nat)
        (c n : Nat) (K x A B : Nat),
        run c (fun K x P Q => g (m P Q) x 0 && f (m P Q) K x P Q) n K x A B = true →
        ∃ pos, (∃ x, g pos x 0 = true) ∧ run c (fun K x P Q => f pos K x P Q) n K x A B = true := by
      intro g f m c n
      induction n with
      | zero =>
        intro K x A B h
        change (g _ x 0 && f _ K x _ B) = true at h
        rw [Bool.and_eq_true] at h
        exact ⟨_, ⟨_, h.1⟩, h.2⟩
      | succ n ih => intro K x A B h; exact ih _ _ _ _ h
    have h' := key (fun pos _ _ => sgH pn A B c pos) (fun pos K x P Q =>
      finH pn A B c true true pos (runH pn A B c false false
        (finH pn A B c false false pos (runH pn A B c true false
          (finH pn A B c true false pos (runH pn A B c false true
            (finH pn A B c false true pos fun _ => true)))))) K x P Q)
      (fun P Q => cond (els (cty c true true)) P Q) (Nat.add A 4) _ K _ 0 0
      (by
        simp only [frc_eq] at h
        exact h)
    obtain ⟨pos, ⟨_, s⟩, r⟩ := h'
    refine ⟨pos, s, ?_⟩
    unfold runH; rw [frc_eq, frc_eq]; exact r
  obtain ⟨pos, hs, h⟩ := first
  obtain ⟨p11, K1, h⟩ := finH_path hA hB hA2 hB2 (fun _ _ _ _ h => h) h
  obtain ⟨p00, K2, h⟩ := finH_path hA hB hA2 hB2 (fun _ _ _ _ h => h) h
  obtain ⟨p10, K3, h⟩ := finH_path hA hB hA2 hB2 (fun _ _ _ _ h => h) h
  obtain ⟨p01, K4, h⟩ := finH_path hA hB hA2 hB2 (fun _ _ _ _ h => h) h
  simp only [sgH, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := hs
  have tr : ∀ (Y : Int) (i : Nat) (b : Bool), pos.testBit i = b → Y = 2 * (i : Int) - ((A + 4 : Nat) : Int) →
      pos.testBit ((Y + ((A + 4 : Nat) : Int)) / 2).toNat = b := by
    intro Y i b h e
    have : ((Y + ((A + 4 : Nat) : Int)) / 2).toNat = i := by omega
    rw [this, h]
  refine ⟨fun Y => pos.testBit ((Y + ((A + 4 : Nat) : Int)) / 2).toNat, c, ⟨tr (4 + pn) _ _ s1 (by omega), tr (6 + 3 * pn) _ _ s2 (by omega),
    tr (10 + pn) _ _ s3 (by omega), tr (8 - pn) _ _ s4 (by omega)⟩, tr (-A - 2) _ _ s5 (by omega),
    tr (B + 2) _ _ s6 (by omega), ?_⟩
  intro i j
  cases i <;> cases j <;> assumption

end K2C
