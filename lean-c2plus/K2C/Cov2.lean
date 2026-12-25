import K2C.Cover
set_option maxRecDepth 100000
set_option Elab.async false
namespace K2C
theorem cov_10 : ((List.range' 170 17).all covA) = true := by decide +kernel
theorem cov_11 : ((List.range' 187 17).all covA) = true := by decide +kernel
theorem cov_12 : ((List.range' 204 17).all covA) = true := by decide +kernel
theorem cov_13 : ((List.range' 221 17).all covA) = true := by decide +kernel
theorem cov_14 : ((List.range' 238 17).all covA) = true := by decide +kernel
end K2C
