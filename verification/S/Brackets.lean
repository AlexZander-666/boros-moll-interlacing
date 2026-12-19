import Boros

namespace BorosMoll
open Finset Polynomial
noncomputable section

def poly (n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (n+1), C (turan n i) * X^i

theorem poly_eval (n : ℕ) (x : ℝ) : (poly n).eval x = row n x := by
  simp [poly, row, eval_finsetSum]

theorem degree_bound (n : ℕ) : (poly n).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ (mem_range.mp hi))

structure Brackets (n : ℕ) where
  left : Fin n → ℝ
  right : Fin n → ℝ
  width : ∀ i, left i < right i
  neg : ∀ i, right i ≤ 0
  disjoint : ∀ i j, i < j → right i ≤ left j
  signs : ∀ i, row n (left i) * row n (right i) < 0

theorem Brackets.prove {n : ℕ} (hn : 0 < n) (I : Brackets n) :
    ∃ a : Fin n → ℝ, Rows n a ∧ ∀ i, I.left i < a i ∧ a i < I.right i := by
  classical
  have e (i : Fin n) : ∃ z, z ∈ Set.Ioo (I.left i) (I.right i) ∧ (poly n).eval z = 0 := by
    have s := I.signs i
    rw [← poly_eval, ← poly_eval] at s
    rcases mul_neg_iff.mp s with h | h
    · exact intermediate_value_Ioo' (I.width i).le (poly n).continuous.continuousOn
        (show 0 ∈ Set.Ioo _ _ from ⟨h.2,h.1⟩)
    · exact intermediate_value_Ioo (I.width i).le (poly n).continuous.continuousOn
        (show 0 ∈ Set.Ioo _ _ from ⟨h.1,h.2⟩)
  choose a ha he using e
  have mono : StrictMono a := fun i j hij =>
    lt_of_lt_of_le (ha i).2 ((I.disjoint i j hij).trans (ha j).1.le)
  have nz : poly n ≠ 0 := by
    intro h
    have s := I.signs ⟨0, hn⟩
    rw [← poly_eval, h, eval_zero, zero_mul] at s
    exact lt_irrefl _ s
  have full : univ.image a = (poly n).roots.toFinset := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (he i))
    · rw [card_image_of_injective _ mono.injective, card_univ, Fintype.card_fin]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (degree_bound n))
  refine ⟨a, ⟨mono,fun i => lt_of_lt_of_le (ha i).2 (I.neg i),?_⟩,ha⟩
  intro x
  rw [← poly_eval]
  change (poly n).IsRoot x ↔ _
  rw [← mem_roots nz, ← Multiset.mem_toFinset, ← full]
  simp only [mem_image, mem_univ, true_and]

theorem brackets_pair {n : ℕ} (hn : 0 < n) (I : Brackets n) (J : Brackets (n+1))
    (h : ∀ i : Fin n, J.right i.castSucc ≤ I.left i ∧ I.right i ≤ J.left i.succ) :
    Pair n := by
  obtain ⟨a, ha, ia⟩ := I.prove hn
  obtain ⟨b, hb, jb⟩ := J.prove (Nat.succ_pos _)
  refine ⟨a,b,ha,hb,fun i => ?_⟩
  exact ⟨(jb i.castSucc).2.trans_le ((h i).1.trans (ia i).1.le),
    (ia i).2.trans_le ((h i).2.trans (jb i.succ).1.le)⟩

theorem step_from_signs {n : ℕ} {a : Fin n → ℝ} (ha : Rows n a)
    (J : Brackets (n+1))
    (h : ∀ i : Fin n, J.right i.castSucc ≤ a i ∧ a i ≤ J.left i.succ) : Pair n := by
  obtain ⟨b, hb, jb⟩ := J.prove (Nat.succ_pos _)
  exact ⟨a,b,ha,hb,fun i => ⟨(jb i.castSucc).2.trans_le (h i).1,
    (h i).2.trans_lt (jb i.succ).1⟩⟩

#print axioms brackets_pair
#print axioms step_from_signs
end
end BorosMoll
