import K2C.Cover
set_option maxRecDepth 100000
set_option Elab.async false
namespace K2C
theorem cov_5 : ((List.range' 85 17).all covA) = true := by decide +kernel
theorem cov_6 : ((List.range' 102 17).all covA) = true := by decide +kernel
theorem cov_7 : ((List.range' 119 17).all covA) = true := by decide +kernel
theorem cov_8 : ((List.range' 136 17).all covA) = true := by decide +kernel
theorem cov_9 : ((List.range' 153 17).all covA) = true := by decide +kernel
end K2C
