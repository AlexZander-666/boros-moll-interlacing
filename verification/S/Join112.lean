import Initial75
import From77
namespace BorosMoll.Fast
theorem pair76 : Pair 76 := checked_pair passed76 passed77 (by decide +kernel) rfl (by decide +kernel)
theorem first112 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 112) : Pair n := by
  rcases lt_trichotomy n 76 with h|h|h
  · exact Initial75 n lo (by omega)
  · rw [h]; exact pair76
  · exact From77 n (by omega) hi
#print axioms first112
end BorosMoll.Fast
