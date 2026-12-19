import From488
import Pair512
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair511 : Pair 511 := checked_pair passed511 passed512 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair511
theorem End488 (n : ℕ) (lo : 488 ≤ n) (hi : n ≤ 512) : Pair n := by
  rcases lt_trichotomy n 511 with h|h|h
  · exact From488 n lo (by omega)
  · rw [h]; exact pair511
  · exact Pair512 n (by omega) hi
#print axioms End488
end BorosMoll.Fast
