import Join292
import From294
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair293 : Pair 293 := checked_pair passed293 passed294 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair293
theorem first333 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 333) : Pair n := by
  rcases lt_trichotomy n 293 with h|h|h
  · exact first292 n lo (by omega)
  · rw [h]; exact pair293
  · exact From294 n (by omega) hi
#print axioms first333
end BorosMoll.Fast
