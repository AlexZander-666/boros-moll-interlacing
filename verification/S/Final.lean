import Join512
import SimpleBM
import CombineMoments

namespace BorosMoll

theorem adjacent_strict : Problem := complete_from_small Fast.first512

theorem original_coefficients_and_roots (n : ℕ) (hn : 1 ≤ n) :
    ∃ (a : Fin n → ℝ) (b : Fin (n+1) → ℝ),
      Rows n a ∧ Rows (n+1) b ∧
      (poly n).natDegree = n ∧ (poly (n+1)).natDegree = n+1 ∧
      (∀ i, (poly n).rootMultiplicity (a i) = 1) ∧
      (∀ j, (poly (n+1)).rootMultiplicity (b j) = 1) ∧
      ∀ i : Fin n, b i.castSucc < a i ∧ a i < b i.succ := by
  obtain ⟨a,b,ha,hb,hab⟩ := adjacent_strict n hn
  obtain ⟨da,_,sa⟩ := rows_exact ha
  obtain ⟨db,_,sb⟩ := rows_exact hb
  exact ⟨a,b,ha,hb,da,db,fun i => sa _ ((ha.2.2 _).mpr ⟨i,rfl⟩),
    fun j => sb _ ((hb.2.2 _).mpr ⟨j,rfl⟩),hab⟩

#print axioms adjacent_strict
#print axioms original_coefficients_and_roots
end BorosMoll
