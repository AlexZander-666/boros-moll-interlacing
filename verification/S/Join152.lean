import Join112
import From114
namespace BorosMoll.Fast
theorem pair113 : Pair 113 :=
  checked_pair passed113 passed114 (by decide +kernel) rfl (crossSlide_ok (by decide +kernel))
theorem first152 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 152) : Pair n := by
  rcases lt_trichotomy n 113 with h|h|h
  · exact first112 n lo (by omega)
  · rw [h]; exact pair113
  · exact From114 n (by omega) hi
#print axioms first152
end BorosMoll.Fast
