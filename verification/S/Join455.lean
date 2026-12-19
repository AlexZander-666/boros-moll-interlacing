import Join417
import From419
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair418 : Pair 418 := checked_pair passed418 passed419 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair418
theorem first455 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 455) : Pair n := by
  rcases lt_trichotomy n 418 with h|h|h
  · exact first417 n lo (by omega)
  · rw [h]; exact pair418
  · exact From419 n (by omega) hi
#print axioms first455
end BorosMoll.Fast
