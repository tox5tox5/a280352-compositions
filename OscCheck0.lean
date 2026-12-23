import OscCore
namespace Osc
set_option maxRecDepth 1000000
theorem c0 : start 781 25 400 = true := by decide +kernel
theorem c16 : start 7181 82 400 = true := by decide +kernel
theorem c32 : start 13581 113 400 = true := by decide +kernel
theorem c48 : start 19981 138 400 = true := by decide +kernel
theorem c64 : start 26381 159 400 = true := by decide +kernel
theorem c80 : start 32781 178 400 = true := by decide +kernel
theorem c96 : start 39181 195 400 = true := by decide +kernel
end Osc
