import From457
import End488
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair487 : Pair 487 := checked_pair passed487 passed488 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair487
theorem End457 (n : ℕ) (lo : 457 ≤ n) (hi : n ≤ 512) : Pair n := by
  rcases lt_trichotomy n 487 with h|h|h
  · exact From457 n lo (by omega)
  · rw [h]; exact pair487
  · exact End488 n (by omega) hi
#print axioms End457
end BorosMoll.Fast
