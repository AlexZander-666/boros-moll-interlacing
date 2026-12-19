import Join152
import From154
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair153 : Pair 153 := checked_pair passed153 passed154 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair153
theorem first192 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 192) : Pair n := by
  rcases lt_trichotomy n 153 with h|h|h
  · exact first152 n lo (by omega)
  · rw [h]; exact pair153
  · exact From154 n (by omega) hi
#print axioms first192
end BorosMoll.Fast
