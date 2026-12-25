import K2C.Shape
/-
  Part 11 (c = 2, ..., 7): exhaustive search for small `n`, and plain paths from data.
-/
set_option maxRecDepth 100000
namespace K2C

/-- bit `k*k` is set for `k < 8` -/
def sqM : Nat := 0x2001002010213
theorem sqM_ok : ((List.range 8).all fun k => Nat.testBit sqM (k * k)) = true := by decide +kernel

def adjS (c x y : Nat) : Bool := (x != y) && decide (c ≤ x + y) && Nat.testBit sqM (x + y - c)

/-- adjacency mask of `x` -/
def adjM (c n x : Nat) : Nat := (List.range' 1 n).foldl (fun m y => cond (adjS c x y) (m ||| 1 <<< y) m) 0

theorem adjM_fold {c x y : Nat} : ∀ (L : List Nat) (m : Nat), (m.testBit y = true ∨ (y ∈ L ∧ adjS c x y = true)) →
    (L.foldl (fun m y => cond (adjS c x y) (m ||| 1 <<< y) m) m).testBit y = true
  | [], m, h => by simpa using h
  | z :: L, m, h => by
    rw [List.foldl_cons]
    refine adjM_fold L _ ?_
    by_cases e : z = y
    · subst e
      rcases h with h | ⟨_, h⟩
      · left; cases adjS c x z <;> simp [Nat.testBit_or, h]
      · left; simp [h, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    · rcases h with h | ⟨h1, h2⟩
      · left; cases adjS c x z <;> simp [Nat.testBit_or, h]
      · right; exact ⟨(List.mem_cons.1 h1).resolve_left (fun h => e h.symm), h2⟩

theorem adjM_bit {c n x y : Nat} (h1 : 1 ≤ y) (h2 : y ≤ n) (h : adjS c x y = true) :
    (adjM c n x).testBit y = true :=
  adjM_fold _ 0 (.inr ⟨List.mem_range'_1.2 (by omega), h⟩)

/-- try the numbers `y0, .., y0+k-1` that are set in `m` -/
def anyR (f : Nat → Bool) (m : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, y => (Nat.testBit m y && f y) || anyR f m k (y + 1)

theorem anyR_of {f : Nat → Bool} {m : Nat} : ∀ k y0 y, y0 ≤ y → y < y0 + k → m.testBit y = true →
    f y = true → anyR f m k y0 = true
  | 0, _, _, h1, h2, _, _ => by omega
  | k + 1, y0, y, h1, h2, h3, h4 => by
    simp only [anyR, Bool.or_eq_true, Bool.and_eq_true]
    by_cases e : y = y0
    · subst e; exact .inl ⟨h3, h4⟩
    · exact .inr (anyR_of k (y0 + 1) y (by omega) (by omega) h3 h4)

/-- `true` if some walk visits `k` more numbers of `1..n` outside the mask `vis`, starting next to `x` -/
def ext (c n : Nat) (A : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, x, vis => frc (Nat.land (A x) (Nat.xor (2 ^ (n + 1) - 1) vis)) fun m =>
      anyR (fun y => ext c n A k y (vis ||| 1 <<< y)) m n 1

def noHamT (c n : Nat) (T : List Nat) : Bool :=
  (List.range' 1 n).all fun s => !ext c n (fun x => T.getD x 0) (n - 1) s (1 <<< s)
def noHam (c n : Nat) : Bool := noHamT c n ((List.range (n + 1)).map (adjM c n))

theorem ext_complete {c n : Nat} {A : Nat → Nat}
    (hA : ∀ x y, x ≤ n → 1 ≤ y → y ≤ n → adjS c x y = true → (A x).testBit y = true) :
    ∀ (l : List Nat) (x vis : Nat), x ≤ n → l.Nodup →
    (∀ y ∈ l, vis.testBit y = false ∧ 1 ≤ y ∧ y ≤ n) → chain (adjS c) x l = true →
    ext c n A l.length x vis = true
  | [], _, _, _, _, _, _ => rfl
  | y :: t, x, vis, hx, nd, hm, hc => by
    simp only [chain, Bool.and_eq_true] at hc
    rw [List.nodup_cons] at nd
    have hy := hm y (by simp)
    show frc _ _ = true
    rw [frc_eq]
    refine anyR_of n 1 y (by omega) (by omega) ?_ ?_
    · show (A x &&& ((2 ^ (n + 1) - 1) ^^^ vis)).testBit y = true
      rw [Nat.testBit_and, hA x y hx hy.2.1 hy.2.2 hc.1, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hy.1]
      simp; omega
    · refine ext_complete hA t y _ hy.2.2 nd.2 (fun z hz => ⟨?_, (hm z (by simp [hz])).2⟩) hc.2
      have hz' : z ≠ y := fun e => nd.1 (e ▸ hz)
      rw [Nat.testBit_or, (hm z (by simp [hz])).1, Nat.one_shiftLeft, Nat.testBit_two_pow]
      simp; omega

theorem adjS_of {c x y k : Nat} (hne : x ≠ y) (h : x + y = k ^ 2 + c) (h42 : x + y ≤ 63) :
    adjS c x y = true := by
  have hk : k < 8 := by
    rcases Nat.lt_or_ge k 8 with g | g
    · exact g
    · have : 64 ≤ k ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul g g
      omega
  have := List.all_eq_true.1 sqM_ok k (List.mem_range.2 hk)
  simp only [adjS, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
  refine ⟨⟨hne, by omega⟩, ?_⟩
  have e : x + y - c = k * k := by rw [← Nat.pow_two]; omega
  rw [e]; exact this

theorem chain_of {c n : Nat} : ∀ (t : List Nat) (s : Nat), (s :: t).Nodup → (∀ y ∈ s :: t, y ≤ n) → n ≤ 31 →
    (∀ i (hi : i + 1 < (s :: t).length), ∃ k : Nat, (s :: t)[i] + (s :: t)[i+1] = k ^ 2 + c) →
    chain (adjS c) s t = true
  | [], _, _, _, _, _ => rfl
  | u :: t, s, nd, hm, hn, h => by
    simp only [chain, Bool.and_eq_true]
    rw [List.nodup_cons] at nd
    obtain ⟨k, hk⟩ := h 0 (by simp)
    have hs := hm s (by simp)
    have hu := hm u (by simp)
    refine ⟨adjS_of (fun e => nd.1 (by simp [e])) (by simpa using hk) (by omega), ?_⟩
    exact chain_of t u nd.2 (fun y hy => hm y (by simp [hy])) hn (fun i hi => by
      have := h (i + 1) (by simp at hi ⊢; omega)
      simpa using this)

/-- a successful exhaustive search rules the ordering out -/
theorem noHam_spec {c n : Nat} (h : noHam c n = true) (h1 : 1 ≤ n) (h2 : n ≤ 31) : ¬ Good c n := by
  rintro ⟨l, p, hs⟩
  have hl : l.length = n := by rw [p.length_eq]; simp
  have nd : l.Nodup := p.nodup_iff.2 (List.nodup_range' 1)
  have mem : ∀ y ∈ l, 1 ≤ y ∧ y ≤ n := fun y hy => by
    have := List.mem_range'_1.1 (p.mem_iff.1 hy); omega
  match l, hl, nd, mem, hs with
  | [], hl, _, _, _ => simp at hl; omega
  | s :: t, hl, nd, mem, hs =>
    have ch := chain_of (n := n) t s nd (fun y hy => (mem y hy).2) h2 hs
    have nd' := List.nodup_cons.1 nd
    have tab : ∀ x y, x ≤ n → 1 ≤ y → y ≤ n → adjS c x y = true →
        (((List.range (n + 1)).map (adjM c n)).getD x 0).testBit y = true := by
      intro x y hx h1 h2 h
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      exact adjM_bit h1 h2 h
    have e := ext_complete tab t s (1 <<< s) (mem s (by simp)).2 nd'.2 (fun y hy =>
      ⟨by rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp; exact fun e => nd'.1 (e ▸ hy),
       mem y (by simp [hy])⟩) ch
    have ht : t.length = n - 1 := by simp at hl; omega
    rw [ht] at e
    unfold noHam noHamT at h
    have := List.all_eq_true.1 h s (List.mem_range'_1.2 (by have := mem s (by simp); omega))
    rw [e] at this; simp at this

/-- a table of exhaustive searches -/
theorem from_table {c N : Nat} {P : Nat → Prop} [DecidablePred P]
    (h : ((List.range' 2 N).all fun n => decide (P n) || noHam c n) = true)
    (hN : N ≤ 30) {n : Nat} (h2 : 2 ≤ n) (h3 : n < N + 2) (hP : ¬ P n) : ¬ Good c n := by
  have := List.all_eq_true.1 h n (List.mem_range'_1.2 (by omega))
  simp only [hP, decide_false, Bool.false_or] at this
  exact noHam_spec this (by omega) (by omega)

/-! ### plain paths for consecutive `n` -/

def colP (A : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | n, D :: L => chkP A (2 * n - (A + 2)) D && colP A (n + 1) L

theorem colP_spec {A : Nat} : ∀ (L : List Nat) (n0 : Nat), A + 2 ≤ 2 * n0 → colP A n0 L = true →
    ∀ n, n0 ≤ n → n < n0 + L.length → Good (A + 2) n
  | [], _, _, _, n, h1, h2 => by simp at h2; omega
  | D :: L, n0, h0, h, n, h1, h2 => by
    simp only [colP, Bool.and_eq_true] at h
    by_cases e : n = n0
    · subst e
      have := (chkP_sound (by omega) h.1).good (by omega)
      have e : (A + (2 * n - (A + 2))) / 2 + 1 = n := by omega
      rw [e] at this; exact this
    · exact colP_spec L (n0 + 1) (by omega) h.2 n (by omega) (by simp at h2; omega)

end K2C
