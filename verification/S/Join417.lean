import Join380
import From382
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair381 : Pair 381 := checked_pair passed381 passed382 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair381
theorem first417 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 417) : Pair n := by
  rcases lt_trichotomy n 381 with h|h|h
  · exact first380 n lo (by omega)
  · rw [h]; exact pair381
  · exact From382 n (by omega) hi
#print axioms first417
end BorosMoll.Fast
