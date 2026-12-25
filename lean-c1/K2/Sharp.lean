import K2.Core
/-
  Extra: 20 cannot be lowered. For n = 17, 18, 19 there is no such ordering.
  The kernel runs a complete search; `srch_complete` says that the search misses nothing.
-/
set_option maxRecDepth 100000
namespace K2

/-- can the numbers of `rem` be appended after `a`? -/
def srch : Nat → Nat → List Nat → Bool
  | 0, _, rem => rem.isEmpty
  | f + 1, a, rem => rem.isEmpty || rem.any fun b => isSq1 (a + b) && srch f b (rem.erase b)

theorem isSq1_complete {s k : Nat} (h : s = k ^ 2 + 1) (hs : s ≤ 100) : isSq1 s = true := by
  unfold isSq1
  rw [List.any_eq_true]
  refine ⟨k, List.mem_range.2 ?_, by simp [h]⟩
  rcases Nat.lt_or_ge k 20 with h' | h'
  · exact h'
  · have := Nat.pow_le_pow_left h' 2
    omega

theorem srch_complete : ∀ (f : Nat) (a : Nat) (l rem : List Nat), l.Perm rem → l.length ≤ f →
    (∀ x ∈ a :: l, x ≤ 50) →
    (∀ i (hi : i + 1 < (a :: l).length), ∃ k, (a :: l)[i] + (a :: l)[i+1] = k ^ 2 + 1) →
    srch f a rem = true
  | f, a, [], rem, hp, _, _, _ => by
    have : rem = [] := by simpa using hp.symm
    subst this; cases f <;> simp [srch]
  | 0, a, b :: l, rem, _, hf, _, _ => by simp at hf
  | f + 1, a, b :: l, rem, hp, hf, hb, hg => by
    have hm : b ∈ rem := hp.mem_iff.1 (by simp)
    simp only [srch, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
    refine .inr ⟨b, hm, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := hg 0 (by simp)
      have h1 := hb a (by simp)
      have h2 := hb b (by simp)
      exact isSq1_complete (by simpa using hk) (by omega)
    · refine srch_complete f b l _ ?_ (by simpa using hf)
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (fun i hi => ?_)
      · exact List.Perm.cons_inv (hp.trans (List.perm_cons_erase hm))
      · simpa using hg (i + 1) (by simpa using hi)

theorem srch_none : ((List.range' 17 3).all fun n => (List.range' 1 n).all fun a =>
    !srch n a ((List.range' 1 n).erase a)) = true := by decide +kernel

end K2

/-- For `n = 17, 18, 19` no such ordering exists. -/
theorem no_ordering_17_18_19 (n : Nat) (h1 : 17 ≤ n) (h2 : n ≤ 19) :
    ¬ ∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ i (hi : i + 1 < l.length), ∃ k : Nat, l[i] + l[i+1] = k ^ 2 + 1 := by
  rintro ⟨l, hp, hg⟩
  have hl := hp.length_eq
  cases l with
  | nil => simp at hl; omega
  | cons a l =>
    have hm : a ∈ List.range' 1 n := hp.mem_iff.1 (by simp)
    have := List.all_eq_true.1 K2.srch_none n (List.mem_range'_1.2 (by omega))
    have := List.all_eq_true.1 this a hm
    have ht := K2.srch_complete n a l ((List.range' 1 n).erase a)
      (List.Perm.cons_inv (hp.trans (List.perm_cons_erase hm))) (by simp at hl; omega)
      (fun x hx => by
        have := hp.mem_iff.1 hx; rw [List.mem_range'_1] at this; omega) hg
    simp [ht] at this
