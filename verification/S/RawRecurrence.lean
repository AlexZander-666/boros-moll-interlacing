import FiniteBM
namespace BorosMoll
open Finset
noncomputable section

def weight (n k : ℕ) : ℤ :=
  (2:ℤ)^k * Nat.choose (2*n-2*k) (n-k) * Nat.choose (n+k) k

theorem raw_range (n i : ℕ) :
    raw n i = ∑ k ∈ range (n+1), weight n k * Nat.choose k i := by
  apply sum_subset (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2))
  intro k hk hki
  have e : k < i := by
    simp only [mem_Icc,not_and] at hki
    have := mem_range.mp hk
    omega
  rw [Nat.choose_eq_zero_of_lt e]
  simp

theorem central_step (m : ℕ) :
    ((m:ℤ)+1) * Nat.choose (2*m+2) (m+1) =
      2*(2*(m:ℤ)+1)*Nat.choose (2*m) m := by
  have a := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq (2*m+1) m)
  have b := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq (2*m) m)
  rw [show 2*m+1-m=m+1 by omega] at b
  push_cast at a b
  rw [add_assoc (2*m) 1 1] at a
  apply mul_right_cancel₀ (by positivity : (m:ℤ)+1 ≠ 0)
  linear_combination ((m:ℤ)+1)*(-a) - 2*((m:ℤ)+1)*b

theorem weight_step (n k : ℕ) (hk : k < n) :
    ((n:ℤ)-k)*(n+k+1)*weight n k =
      (2*(n:ℤ)-2*k-1)*(k+1)*weight n (k+1) := by
  let m := n-(k+1)
  have a := central_step m
  have b := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq (n+k) k)
  push_cast at b
  unfold weight
  rw [show 2*n-2*k=2*m+2 by unfold m;omega,show n-k=m+1 by unfold m;omega,
    show 2*n-2*(k+1)=2*m by unfold m;omega,← add_assoc n k 1,pow_succ]
  have e : (n:ℤ) - k = m + 1 := by unfold m; omega
  rw [e, show 2*(n:ℤ)-2*k-1=2*m+1 by omega]
  linear_combination ((n:ℤ)+k+1) * 2^k * (Nat.choose (n+k) k:ℤ) * a +
    2*(2*(m:ℤ)+1)*2^k*(Nat.choose (2*m) m:ℤ) * b

theorem choose_step (k i : ℕ) :
    ((i:ℤ)+1)*Nat.choose k (i+1) = ((k:ℤ)-i)*Nat.choose k i := by
  by_cases e : i ≤ k
  · have b := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq k i)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub e] at b
    push_cast at b
    linear_combination b
  · rw [Nat.choose_eq_zero_of_lt (show k < i+1 by omega),
      Nat.choose_eq_zero_of_lt (show k < i by omega)]
    simp

def flux (n i k : ℕ) : ℤ :=
  ((n:ℤ)-k)*(n+k+1)*weight n k * Nat.choose k i

theorem flux_sum (n i : ℕ) :
    ∑ k ∈ range (n+1), flux n i k =
      ∑ k ∈ range (n+1), (2*(n:ℤ)-2*k+1)*((k:ℤ)-i)*weight n k*Nat.choose k i := by
  let g (k : ℕ) := (2*(n:ℤ)-2*k+1)*((k:ℤ)-i)*weight n k*Nat.choose k i
  have z : g 0 = 0 := by
    cases i <;> simp [g]
  change _ = ∑ k ∈ range (n+1), g k
  rw [sum_range_succ, sum_range_succ' g, z, add_zero, show flux n i n=0 by simp [flux], add_zero]
  apply sum_congr rfl
  intro k hk
  have d : ((k:ℤ)+1-i)*Nat.choose (k+1) i = ((k:ℤ)+1)*Nat.choose k i := by
    cases i with
    | zero => simp
    | succ i =>
      have a := choose_step k i
      rw [Nat.choose_succ_succ]
      push_cast
      linear_combination -a
  unfold flux g
  rw [weight_step n k (mem_range.mp hk)]
  push_cast
  linear_combination -(2*(n:ℤ)-2*k-1)*weight n (k+1)*d

theorem raw_recurrence (n i : ℕ) :
    ((n:ℤ)-i)*(n+i+1)*raw n i =
    (2*(n:ℤ)+1)*(i+1)*raw n (i+1) - ((i:ℤ)+1)*(i+2)*raw n (i+2) := by
  have e := sub_eq_zero.mpr (flux_sum n i)
  rw [← sub_eq_zero, raw_range, raw_range, raw_range, mul_sum, mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_sub_distrib]
  rw [← sum_sub_distrib] at e
  refine Eq.trans (sum_congr rfl ?_) e
  intro k _
  have a := choose_step k i
  have b := choose_step k (i+1)
  push_cast at b
  unfold flux
  linear_combination weight n k * (((k:ℤ)-i-1-(2*n+1))*a + ((i:ℤ)+1)*b)

#print axioms raw_recurrence
end
end BorosMoll
