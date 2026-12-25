import K2C.Cover
set_option maxRecDepth 100000
set_option Elab.async false
namespace K2C
theorem cov_0 : ((List.range' 0 17).all covA) = true := by decide +kernel
theorem cov_1 : ((List.range' 17 17).all covA) = true := by decide +kernel
theorem cov_2 : ((List.range' 34 17).all covA) = true := by decide +kernel
theorem cov_3 : ((List.range' 51 17).all covA) = true := by decide +kernel
theorem cov_4 : ((List.range' 68 17).all covA) = true := by decide +kernel
end K2C
