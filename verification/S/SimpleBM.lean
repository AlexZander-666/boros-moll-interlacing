import Brackets

namespace BorosMoll
open Finset Polynomial
noncomputable section

theorem rows_exact {n : ℕ} {a : Fin n → ℝ} (h : Rows n a) :
    (poly n).natDegree = n ∧ (poly n).roots.Nodup ∧
    ∀ x, row n x = 0 → (poly n).rootMultiplicity x = 1 := by
  classical
  have nz : poly n ≠ 0 := by
    intro h0
    obtain ⟨i,hi⟩ := (h.2.2 0).mp (by rw [← poly_eval,h0,eval_zero])
    exact (ne_of_lt (h.2.1 i)) hi
  have sub : univ.image a ⊆ (poly n).roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots nz).mpr
    rw [IsRoot.def, poly_eval]
    exact (h.2.2 _).mpr ⟨i,rfl⟩
  have lo := card_le_card sub
  rw [card_image_of_injective _ h.1.injective,card_univ,Fintype.card_fin] at lo
  have bound := Multiset.toFinset_card_le (poly n).roots
  have cnt := card_roots' (poly n)
  have deg := degree_bound n
  have nod : (poly n).roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (le_antisymm bound (cnt.trans (deg.trans lo)))
  refine ⟨le_antisymm deg (lo.trans (bound.trans cnt)),nod,?_⟩
  intro x hx
  have mem : x ∈ (poly n).roots := by
    rw [mem_roots nz,IsRoot.def,poly_eval]
    exact hx
  rw [← count_roots]
  exact le_antisymm (Multiset.nodup_iff_count_le_one.mp nod x)
    (Multiset.count_pos.mpr mem)

#print axioms rows_exact
end
end BorosMoll
