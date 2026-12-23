import OscCore
namespace Osc
set_option maxRecDepth 1000000
theorem c4 : start 2381 46 400 = true := by decide +kernel
theorem c20 : start 8781 91 400 = true := by decide +kernel
theorem c36 : start 15181 120 400 = true := by decide +kernel
theorem c52 : start 21581 144 400 = true := by decide +kernel
theorem c68 : start 27981 164 400 = true := by decide +kernel
theorem c84 : start 34381 182 400 = true := by decide +kernel
theorem c100 : start 40781 199 400 = true := by decide +kernel
end Osc
