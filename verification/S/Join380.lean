import Join333
import From335
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair334 : Pair 334 := checked_pair passed334 passed335 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair334
theorem first380 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 380) : Pair n := by
  rcases lt_trichotomy n 334 with h|h|h
  · exact first333 n lo (by omega)
  · rw [h]; exact pair334
  · exact From335 n (by omega) hi
#print axioms first380
end BorosMoll.Fast
