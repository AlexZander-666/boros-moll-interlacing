import Join455
import End457
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair456 : Pair 456 := checked_pair passed456 passed457 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair456
theorem first512 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 512) : Pair n := by
  rcases lt_trichotomy n 456 with h|h|h
  · exact first455 n lo (by omega)
  · rw [h]; exact pair456
  · exact End457 n (by omega) hi
#print axioms first512
end BorosMoll.Fast
