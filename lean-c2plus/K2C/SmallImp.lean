import K2C.SmallSearch
/- Exhaustive searches for the small n that have no ordering. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace K2C
theorem imp_2_3 : noHam 2 3 = true := by decide +kernel
theorem imp_2_4 : noHam 2 4 = true := by decide +kernel
theorem imp_2_5 : noHam 2 5 = true := by decide +kernel
theorem imp_2_6 : noHam 2 6 = true := by decide +kernel
theorem imp_2_7 : noHam 2 7 = true := by decide +kernel
theorem imp_2_8 : noHam 2 8 = true := by decide +kernel
theorem imp_2_9 : noHam 2 9 = true := by decide +kernel
theorem imp_2_10 : noHam 2 10 = true := by decide +kernel
theorem imp_2_11 : noHam 2 11 = true := by decide +kernel
theorem imp_2_12 : noHam 2 12 = true := by decide +kernel
theorem imp_2_13 : noHam 2 13 = true := by decide +kernel
theorem imp_2_14 : noHam 2 14 = true := by decide +kernel
theorem imp_2_19 : noHam 2 19 = true := by decide +kernel
theorem imp_2_20 : noHam 2 20 = true := by decide +kernel
theorem imp_3_6 : noHam 3 6 = true := by decide +kernel
theorem imp_3_7 : noHam 3 7 = true := by decide +kernel
theorem imp_3_8 : noHam 3 8 = true := by decide +kernel
theorem imp_3_9 : noHam 3 9 = true := by decide +kernel
theorem imp_3_10 : noHam 3 10 = true := by decide +kernel
theorem imp_3_14 : noHam 3 14 = true := by decide +kernel
theorem imp_3_15 : noHam 3 15 = true := by decide +kernel
theorem imp_3_19 : noHam 3 19 = true := by decide +kernel
theorem imp_4_2 : noHam 4 2 = true := by decide +kernel
theorem imp_4_5 : noHam 4 5 = true := by decide +kernel
theorem imp_4_6 : noHam 4 6 = true := by decide +kernel
theorem imp_4_10 : noHam 4 10 = true := by decide +kernel
theorem imp_4_11 : noHam 4 11 = true := by decide +kernel
theorem imp_4_14 : noHam 4 14 = true := by decide +kernel
theorem imp_5_2 : noHam 5 2 = true := by decide +kernel
theorem imp_5_3 : noHam 5 3 = true := by decide +kernel
theorem imp_5_7 : noHam 5 7 = true := by decide +kernel
theorem imp_5_10 : noHam 5 10 = true := by decide +kernel
theorem imp_5_15 : noHam 5 15 = true := by decide +kernel
theorem imp_6_2 : noHam 6 2 = true := by decide +kernel
theorem imp_6_3 : noHam 6 3 = true := by decide +kernel
theorem imp_6_4 : noHam 6 4 = true := by decide +kernel
theorem imp_6_11 : noHam 6 11 = true := by decide +kernel
theorem imp_7_2 : noHam 7 2 = true := by decide +kernel
theorem imp_7_3 : noHam 7 3 = true := by decide +kernel
theorem imp_7_4 : noHam 7 4 = true := by decide +kernel
theorem imp_7_5 : noHam 7 5 = true := by decide +kernel
theorem imp_7_11 : noHam 7 11 = true := by decide +kernel
theorem bad2 {n : Nat} (h1 : 2 ≤ n) (h2 : n < 21) (hP : ¬ (n = 2 ∨ (15 ≤ n ∧ n ≤ 18))) : ¬ Good 2 n := by
  apply noHam_spec _ (by omega) (by omega)
  have : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 19 ∨ n = 20 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact imp_2_3
  · exact imp_2_4
  · exact imp_2_5
  · exact imp_2_6
  · exact imp_2_7
  · exact imp_2_8
  · exact imp_2_9
  · exact imp_2_10
  · exact imp_2_11
  · exact imp_2_12
  · exact imp_2_13
  · exact imp_2_14
  · exact imp_2_19
  · exact imp_2_20
theorem bad3 {n : Nat} (h1 : 2 ≤ n) (h2 : n < 20) (hP : ¬ ((2 ≤ n ∧ n ≤ 5) ∨ (11 ≤ n ∧ n ≤ 13) ∨ (16 ≤ n ∧ n ≤ 18))) : ¬ Good 3 n := by
  apply noHam_spec _ (by omega) (by omega)
  have : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 14 ∨ n = 15 ∨ n = 19 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact imp_3_6
  · exact imp_3_7
  · exact imp_3_8
  · exact imp_3_9
  · exact imp_3_10
  · exact imp_3_14
  · exact imp_3_15
  · exact imp_3_19
theorem bad4 {n : Nat} (h1 : 2 ≤ n) (h2 : n < 15) (hP : ¬ ((3 ≤ n ∧ n ≤ 4) ∨ (7 ≤ n ∧ n ≤ 9) ∨ (12 ≤ n ∧ n ≤ 13))) : ¬ Good 4 n := by
  apply noHam_spec _ (by omega) (by omega)
  have : n = 2 ∨ n = 5 ∨ n = 6 ∨ n = 10 ∨ n = 11 ∨ n = 14 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact imp_4_2
  · exact imp_4_5
  · exact imp_4_6
  · exact imp_4_10
  · exact imp_4_11
  · exact imp_4_14
theorem bad5 {n : Nat} (h1 : 2 ≤ n) (h2 : n < 16) (hP : ¬ ((4 ≤ n ∧ n ≤ 6) ∨ (8 ≤ n ∧ n ≤ 9) ∨ (11 ≤ n ∧ n ≤ 14))) : ¬ Good 5 n := by
  apply noHam_spec _ (by omega) (by omega)
  have : n = 2 ∨ n = 3 ∨ n = 7 ∨ n = 10 ∨ n = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact imp_5_2
  · exact imp_5_3
  · exact imp_5_7
  · exact imp_5_10
  · exact imp_5_15
theorem bad6 {n : Nat} (h1 : 2 ≤ n) (h2 : n < 12) (hP : ¬ (5 ≤ n ∧ n ≤ 10)) : ¬ Good 6 n := by
  apply noHam_spec _ (by omega) (by omega)
  have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact imp_6_2
  · exact imp_6_3
  · exact imp_6_4
  · exact imp_6_11
theorem bad7 {n : Nat} (h1 : 2 ≤ n) (h2 : n < 12) (hP : ¬ (6 ≤ n ∧ n ≤ 10)) : ¬ Good 7 n := by
  apply noHam_spec _ (by omega) (by omega)
  have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact imp_7_2
  · exact imp_7_3
  · exact imp_7_4
  · exact imp_7_5
  · exact imp_7_11
end K2C
