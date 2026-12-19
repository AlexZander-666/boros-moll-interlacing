import Jacobi

namespace BorosMoll
open Finset
noncomputable section

def bc (a n j : ℕ) : ℝ :=
  ((n+a).choose j : ℝ) * (n.choose j : ℝ) / ((j+a).choose j : ℝ)

lemma bc_top (a n j : ℕ) (hj : j ≤ n) :
    bc a n j * (n+1:ℝ) * (n+1+a:ℝ) =
      bc a (n+1) j * (n+1-j:ℝ) * (n+1+a-j:ℝ) := by
  have h₁ := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq n j)
  have h₂ := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_mul_succ_eq (n+a) j)
  rw [show n+a+1=n+1+a by omega] at h₂
  push_cast [Nat.cast_sub (by omega : j ≤ n+1), Nat.cast_sub (by omega : j ≤ n+1+a)] at h₁ h₂
  unfold bc
  calc
    _ = ((n+a).choose j * (n+1+a:ℝ)) * (n.choose j * (n+1:ℝ)) / (j+a).choose j := by ring
    _ = _ := by rw [h₁,h₂];ring

lemma bc_diag (a n j : ℕ) :
    bc a n j * (n+1:ℝ) * (n+1+a:ℝ) =
      bc a (n+1) (j+1) * (j+1:ℝ) * (j+1+a:ℝ) := by
  have h₁ := congrArg (Nat.cast (R:=ℝ)) (Nat.add_one_mul_choose_eq n j)
  have h₂ := congrArg (Nat.cast (R:=ℝ)) (Nat.add_one_mul_choose_eq (n+a) j)
  have h₃ := congrArg (Nat.cast (R:=ℝ)) (Nat.add_one_mul_choose_eq (j+a) j)
  rw [show n+a+1=n+1+a by omega] at h₂
  rw [show j+a+1=j+1+a by omega] at h₃
  push_cast at h₁ h₂ h₃
  have h₄ : 0 < ((j+a).choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h₅ : 0 < ((j+1+a).choose (j+1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold bc
  calc
    _ = ((n+1+a:ℝ) * (n+a).choose j) * ((n+1:ℝ) * n.choose j) / (j+a).choose j := by ring
    _ = _ := by
      rw [h₁,h₂]
      field_simp
      linear_combination -((n+1+a).choose (j+1):ℝ) * ((n+1).choose (j+1):ℝ) * h₃

def bern (n j : ℕ) (x : ℝ) := ((x-1)/2)^j * ((x+1)/2)^(n-j)
def frow (a n : ℕ) (x : ℝ) := ∑ j ∈ range (n+1), bc a n j * bern n j x
def opp (a n : ℕ) : ℝ := n+1+2*(a:ℝ)
def headPart (a n j : ℕ) (x : ℝ) := (opp a n + 2*j) * (n+1-j:ℝ) *
    (n+1+a-j:ℝ) * bc a (n+1) j * bern (n+1) j x
def tailPart (a n j : ℕ) (x : ℝ) := (opp a n + 2*(n+1-j:ℝ)) * j *
    (j+a:ℝ) * bc a (n+1) j * bern (n+1) j x

lemma part_sum (a n j : ℕ) (x : ℝ) :
    headPart a n j x + tailPart a n j x =
      opp a n * (n+1:ℝ) * (n+1+a:ℝ) * (bc a (n+1) j * bern (n+1) j x) := by
  unfold headPart tailPart opp
  ring

lemma part_shift (a n : ℕ) (x : ℝ) :
    ∑ j ∈ range (n+1), (headPart a n j x + tailPart a n (j+1) x) =
      opp a n * (n+1:ℝ) * (n+1+a:ℝ) * frow a (n+1) x := by
  unfold frow
  rw [mul_sum]
  simp_rw [← part_sum]
  rw [sum_add_distrib,sum_add_distrib,
    sum_range_succ (fun j => headPart a n j x) (n+1),
    sum_range_succ' (fun j => tailPart a n j x) (n+1)]
  simp [headPart,tailPart]

lemma bern_deriv (n j : ℕ) (hj : j ≤ n) (x : ℝ) :
    ∃ d : ℝ, HasDerivAt (bern n j) d x ∧
      (x^2-1)*d = ((x+1)*j+(x-1)*(n-j:ℝ))*bern n j x := by
  have aux (z : ℝ) (m : ℕ) : ∃ d : ℝ, HasDerivAt (fun y : ℝ => ((y+z)/2)^m) d x ∧
      (x+z)*d = m*((x+z)/2)^m := by
    have h := (((hasDerivAt_id' x).add_const z).div_const 2).pow m
    refine ⟨_,h,?_⟩
    cases m with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one,pow_succ];ring
  obtain ⟨s,hs,he⟩ := aux (-1) j
  obtain ⟨t,ht,hf⟩ := aux 1 (n-j)
  simp only [←sub_eq_add_neg] at hs he
  rw [Nat.cast_sub hj] at hf
  refine ⟨_,hs.mul ht,?_⟩
  unfold bern
  linear_combination ((x+1)*((x+1)/2)^(n-j))*he + ((x-1)*((x-1)/2)^j)*hf

lemma basis_shift (a n j : ℕ) (hj : j ≤ n) (x : ℝ) :
    headPart a n j x + tailPart a n (j+1) x = (n+1:ℝ)*(n+1+a:ℝ)*bc a n j *
      (opp a n*x + (x+1)*j + (x-1)*(n-j:ℝ)) * bern n j x := by
  have ht : bern (n+1) j x = (x+1)/2 * bern n j x := by
    unfold bern
    rw [show n+1-j=n-j+1 by omega,pow_succ]
    ring
  have hd : bern (n+1) (j+1) x = (x-1)/2 * bern n j x := by
    unfold bern
    rw [show n+1-(j+1)=n-j by omega,pow_succ]
    ring
  unfold headPart tailPart
  rw [ht,hd]
  push_cast
  linear_combination
    -((opp a n + 2*j) * ((x+1)/2) * bern n j x) * bc_top a n j hj
    -((opp a n + 2*(n-j:ℝ)) * ((x-1)/2) * bern n j x) * bc_diag a n j


theorem frow_succ (a n : ℕ) (x d : ℝ) (hd : HasDerivAt (frow a n) d x) :
    frow a (n+1) x = x*frow a n x - (1-x^2)*d/opp a n := by
  have hj : ∀ j ∈ range (n+1), j ≤ n := fun j h => Nat.le_of_lt_succ (mem_range.mp h)
  have hd' : d = ∑ j ∈ range (n+1), bc a n j * deriv (bern n j) x := by
    apply hd.unique
    apply HasDerivAt.fun_sum (A:=fun j y => bc a n j * bern n j y)
    intro j h
    obtain ⟨_,h₁,_⟩ := bern_deriv n j (hj j h) x
    rw [h₁.deriv]
    exact h₁.const_mul _
  have hp : 0 < opp a n * (n+1:ℝ) * (n+1+a:ℝ) := by unfold opp; positivity
  apply mul_left_cancel₀ hp.ne'
  rw [←part_shift,hd']
  unfold frow
  simp only [mul_sum,sum_div,←sum_sub_distrib]
  apply sum_congr rfl
  intro j h
  obtain ⟨_,h₁,h₂⟩ := bern_deriv n j (hj j h) x
  rw [basis_shift a n j (hj j h),h₁.deriv]
  have hp' : 0 < opp a n := by unfold opp; positivity
  field_simp
  linear_combination -bc a n j*h₂

lemma C_bern (n : ℕ) : C n = frow 1 n := by
  induction n with
  | zero => ext x; simp [C,jac,frow,bc,bern]
  | succ n ih =>
    ext x
    have h := (jac_ode n).dC x
    rw [ih] at h
    rw [C_succ,ih,frow_succ _ _ _ _ h,show opp 1 n = (n+3:ℝ) by unfold opp;norm_num;ring]

lemma L_bern (n : ℕ) : L n = frow 0 n := by
  induction n with
  | zero => ext x; simp [L,C,D,jac,frow,bc,bern]
  | succ n ih =>
    ext x
    have h := L_deriv n x
    rw [ih] at h
    rw [L_succ,ih,frow_succ _ _ _ _ h,show opp 0 n = (n+1:ℝ) by simp [opp]]

lemma bc_zero (n j : ℕ) : bc 0 n j = (n.choose j:ℝ)^2 := by simp [bc,sq]

lemma bc_one (n j : ℕ) :
    bc 1 n j = (n.choose j:ℝ)^2 -
      (if j = 0 then 0 else (n.choose (j-1):ℝ) * n.choose (j+1)) := by
  cases j with
  | zero => simp [bc]
  | succ j =>
    have h₁ := congrArg (Nat.cast (R:=ℝ)) (Nat.add_one_mul_choose_eq n j)
    have h₂ := congrArg (Nat.cast (R:=ℝ)) (Nat.add_one_mul_choose_eq n (j+1))
    rw [Nat.choose_succ_succ] at h₁ h₂
    push_cast at h₁ h₂
    simp [bc,Nat.choose_succ_succ]
    field_simp
    linear_combination ((n.choose (j+1)):ℝ)*h₁ - ((n.choose j):ℝ)*h₂

#print axioms C_bern
#print axioms L_bern
#print axioms bc_one
end
end BorosMoll
