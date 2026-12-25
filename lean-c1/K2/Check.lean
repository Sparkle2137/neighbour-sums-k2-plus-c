import K2.Core
/-
  Part 2: a checker for the base cases that the kernel can run quickly.
  An ordering is stored as one number: base-64 digits k, next = k^2 + 1 - current.
-/
namespace K2

/-- the ordering encoded by `K`, starting at `x` -/
def dec : Nat → Nat → Nat → List Nat
  | 0, _, x => [x]
  | f + 1, K, x => x :: dec f (K / 64) ((K % 64) * (K % 64) + 1 - x)

/-- `force x f = f x`; it makes the kernel evaluate `x` before going on -/
def force (x : Nat) (f : Nat → Bool) : Bool := Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x

theorem force_eq (x : Nat) (f : Nat → Bool) : force x f = f x := by cases x <;> rfl

/-- walks along the encoded ordering, collecting the visited numbers in two bit masks:
    `A` for the sign of the current number, `B` for the other sign -/
def run (c : Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, x, A, B => c x (A ||| 1 <<< x) B
  | f + 1, K, x, A, B =>
    force (A ||| 1 <<< x) fun A' => force (K % 64) fun k => force (k * k + 1 - x) fun x' =>
      force (K / 64) fun K' => run c f K' x' B A'

theorem dec_length : ∀ f K x, (dec f K x).length = f + 1
  | 0, _, _ => rfl
  | f + 1, K, x => by simp [dec, dec_length f]

theorem dec_head (f K x : Nat) : x ∈ dec f K x := by cases f <;> simp [dec]

theorem bit_or (A x i : Nat) :
    (A ||| 1 <<< x).testBit i = true ↔ A.testBit i = true ∨ i = x := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, @eq_comm _ x i]

/-- what a successful run tells -/
theorem run_spec {c : Nat → Nat → Nat → Bool} : ∀ f K x A B, run c f K x A B = true →
    ∃ z P Q, c z P Q = true ∧
      (∀ i, P.testBit i = true ∨ Q.testBit i = true →
        A.testBit i = true ∨ B.testBit i = true ∨ i ∈ dec f K x) ∧
      ∀ (σ : Nat → Bool) (b : Bool), (∀ i, P.testBit i = true → σ i = b) →
        (∀ i, Q.testBit i = true → σ i = !b) →
        (∀ i, A.testBit i = true → σ i = (if f % 2 = 0 then b else !b)) ∧
        (∀ i, B.testBit i = true → σ i = !(if f % 2 = 0 then b else !b)) ∧
        σ x = (if f % 2 = 0 then b else !b) ∧
        ((∀ y ∈ dec f K x, 1 ≤ y) → Walk (R σ) x z (dec f K x))
  | 0, K, x, A, B, h => by
    refine ⟨x, _, _, h, ?_, ?_⟩
    · intro i hi
      rw [bit_or] at hi
      rcases hi with (hi | hi) | hi
      · exact .inl hi
      · exact .inr (.inr (by simp [dec, hi]))
      · exact .inr (.inl hi)
    · intro σ b hP hQ
      refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun _ => .one x⟩
      · simpa using hP i ((bit_or _ _ _).2 (.inl hi))
      · simpa using hQ i hi
      · simpa using hP x ((bit_or _ _ _).2 (.inr rfl))
  | f + 1, K, x, A, B, h => by
    simp only [run, force_eq] at h
    obtain ⟨z, P, Q, hc, hm, hs⟩ := run_spec f _ _ _ _ h
    refine ⟨z, P, Q, hc, ?_, ?_⟩
    · intro i hi
      rcases hm i hi with h | h | h
      · exact .inr (.inl h)
      · rcases (bit_or _ _ _).1 h with h | h
        · exact .inl h
        · exact .inr (.inr (by simp [dec, h]))
      · exact .inr (.inr (by simp [dec, h]))
    · intro σ b hP hQ
      obtain ⟨sA, sB, sx, w⟩ := hs σ b hP hQ
      have flip : (!(if f % 2 = 0 then b else !b)) = (if (f + 1) % 2 = 0 then b else !b) := by
        rcases Nat.mod_two_eq_zero_or_one f with e | e
        · have : (f + 1) % 2 = 1 := by omega
          simp [e, this]
        · have : (f + 1) % 2 = 0 := by omega
          simp [e, this]
      have hx : σ x = (if (f + 1) % 2 = 0 then b else !b) := by
        rw [← flip]; exact sB x ((bit_or _ _ _).2 (.inr rfl))
      refine ⟨fun i hi => ?_, fun i hi => ?_, hx, fun hy => ?_⟩
      · rw [← flip]; exact sB i ((bit_or _ _ _).2 (.inl hi))
      · rw [← flip, Bool.not_not]; exact sA i hi
      · rw [dec] at hy ⊢
        have h1 : 1 ≤ (K % 64) * (K % 64) + 1 - x := hy _ (by simp [dec_head])
        refine .cons ⟨⟨K % 64, ?_⟩, ?_⟩ (w (fun y h => hy y (by simp [h])))
        · rw [Nat.pow_two]; omega
        · rw [hx, sx, ← flip]

/-- the check for one `n`: `a` encodes the odd ordering, `b` the even one -/
def chk (n a b : Nat) : Bool :=
  run (fun z P Q => z == 3 && run (fun w Q' P' => w == 2 &&
      (P ||| Q == 2 ^ (od n + 1) - 2) && (P' ||| Q' == 2 ^ (ev n + 1) - 2) &&
      ((P ||| P') &&& (Q ||| Q') == 0) &&
      (P ||| P').testBit 3 && !(P ||| P').testBit 2 &&
      ((P ||| P').testBit (n + 1) == (n % 2 == 0))) (ev n - 1) b 1 0 0)
    (od n - 1) a 1 0 0

theorem full_bit {m i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ m) :
    (2 ^ (m + 1) - 2).testBit i = true := by
  have e : 2 ^ (m + 1) - 2 = 2 ^ 1 * (2 ^ m - 1) := by
    rw [Nat.pow_succ, Nat.mul_sub, Nat.mul_comm]
  rw [e, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  simp; omega

theorem chk_sound {n a b : Nat} (hn : 2 ≤ n) (h : chk n a b = true) : H n := by
  unfold chk at h
  obtain ⟨z, P, Q, hc, mo, so⟩ := run_spec _ _ _ _ _ h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨rfl, hc⟩ := hc
  obtain ⟨w, Q', P', hd, me, se⟩ := run_spec _ _ _ _ _ hc
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hd
  obtain ⟨⟨⟨⟨⟨⟨rfl, uo⟩, ue⟩, dj⟩, b3⟩, b2⟩, last⟩ := hd
  have lo : od n - 1 + 1 = od n := by unfold od; omega
  have le : ev n - 1 + 1 = ev n := by unfold ev; omega
  have po : (dec (od n - 1) a 1).Perm (List.range' 1 (od n)) := by
    apply perm_range _ (by rw [dec_length, lo])
    intro y y1 y2
    have := full_bit y1 y2
    rw [← uo, Nat.testBit_or, Bool.or_eq_true] at this
    simpa using mo y this
  have pe : (dec (ev n - 1) b 1).Perm (List.range' 1 (ev n)) := by
    apply perm_range _ (by rw [dec_length, le])
    intro y y1 y2
    have := full_bit y1 y2
    rw [← ue, Nat.testBit_or, Bool.or_eq_true] at this
    simpa using me y this.symm
  have no : ∀ i, (Q ||| Q').testBit i = true → (P ||| P').testBit i = false := by
    intro i hi
    have : ((P ||| P') &&& (Q ||| Q')).testBit i = false := by rw [dj]; simp
    rw [Nat.testBit_and, hi] at this; simpa using this
  obtain ⟨-, -, x1, w1⟩ := so (P ||| P').testBit true
    (fun i hi => by rw [Nat.testBit_or, hi]; rfl)
    (fun i hi => no i (by rw [Nat.testBit_or, hi]; rfl))
  obtain ⟨-, -, x2, w2⟩ := se (P ||| P').testBit false
    (fun i hi => no i (by rw [Nat.testBit_or, hi]; simp))
    (fun i hi => by rw [Nat.testBit_or, hi]; simp)
  have pos : ∀ {m : Nat} {l : List Nat}, l.Perm (List.range' 1 m) → ∀ y ∈ l, 1 ≤ y := by
    intro m l hp y hy
    have := hp.mem_iff.1 hy; rw [List.mem_range'_1] at this; exact this.1
  have p1 : (od n - 1) % 2 = 0 := by unfold od; omega
  have w1 := w1 (pos po)
  have w2 := w2 (pos pe)
  exact ⟨_, _, _, w1, w2, po, pe, by simpa [p1] using x1, b2, b3, last⟩

/-- check of a block of consecutive values of `n` -/
def chkAll : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | n, (a, b) :: L => chk n a b && chkAll (n + 1) L

theorem chkAll_sound : ∀ (L : List (Nat × Nat)) (m : Nat), 2 ≤ m → chkAll m L = true →
    ∀ n, m ≤ n → n < m + L.length → H n
  | [], m, _, _, n, h1, h2 => by simp at h2; omega
  | (a, b) :: L, m, hm, h, n, h1, h2 => by
    simp only [chkAll, Bool.and_eq_true] at h
    by_cases e : n = m
    · subst e; exact chk_sound hm h.1
    · exact chkAll_sound L (m + 1) (by omega) h.2 n (by omega) (by simp at h2; omega)

end K2
