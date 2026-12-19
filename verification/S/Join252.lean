import Join192
import From194
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair193 : Pair 193 := checked_pair passed193 passed194 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair193
theorem first252 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 252) : Pair n := by
  rcases lt_trichotomy n 193 with h|h|h
  · exact first192 n lo (by omega)
  · rw [h]; exact pair193
  · exact From194 n (by omega) hi
#print axioms first252
end BorosMoll.Fast
