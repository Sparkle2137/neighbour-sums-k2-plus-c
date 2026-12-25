import K2C.Cover
set_option maxRecDepth 100000
set_option Elab.async false
namespace K2C
theorem cov_15 : ((List.range' 255 17).all covA) = true := by decide +kernel
theorem cov_16 : ((List.range' 272 17).all covA) = true := by decide +kernel
theorem cov_17 : ((List.range' 289 17).all covA) = true := by decide +kernel
theorem cov_18 : ((List.range' 306 17).all covA) = true := by decide +kernel
theorem cov_19 : ((List.range' 323 17).all covA) = true := by decide +kernel
end K2C
