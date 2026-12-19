import Rows.R512
import Rows.R513
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair512 : Pair 512 := checked_pair passed512 passed513 (by decide +kernel) rfl (by decide +kernel)
#print axioms pair512
theorem Pair512 (n : ℕ) (low : 512 ≤ n) (high : n ≤ 512) : Pair n := by
  interval_cases n
  · exact pair512
#print axioms Pair512
end BorosMoll.Fast
