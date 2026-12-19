import Join252
import From254
namespace BorosMoll.Fast
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem pair253 : Pair 253 := checked_pair passed253 passed254 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
#print axioms pair253
theorem first292 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 292) : Pair n := by
  rcases lt_trichotomy n 253 with h|h|h
  · exact first252 n lo (by omega)
  · rw [h]; exact pair253
  · exact From254 n (by omega) hi
#print axioms first292
end BorosMoll.Fast
