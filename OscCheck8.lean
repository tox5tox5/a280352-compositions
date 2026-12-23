import OscCore
namespace Osc
set_option maxRecDepth 1000000
theorem c8 : start 3981 60 400 = true := by decide +kernel
theorem c24 : start 10381 99 400 = true := by decide +kernel
theorem c40 : start 16781 126 400 = true := by decide +kernel
theorem c56 : start 23181 149 400 = true := by decide +kernel
theorem c72 : start 29581 169 400 = true := by decide +kernel
theorem c88 : start 35981 187 400 = true := by decide +kernel
theorem c104 : start 42381 203 400 = true := by decide +kernel
end Osc
