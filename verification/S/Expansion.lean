import KernelSlice
namespace BorosMoll
open MeasureTheory Real Finset
noncomputable section

def offCoeff (n i : ℕ) : ℝ :=
  if i=0 then 0 else (n.choose (i-1):ℝ) * n.choose (i+1)
def rowBlend (n i : ℕ) (z v : ℝ) :=
  (n.choose i:ℝ)^2 * blend n i i z v -
    offCoeff n i * blend n (i-1) (i+1) z v

def mass0 (n : ℕ) (z v : ℝ) :=
  jacobian (pval z v) * jacobian (qval z v) * (susc z v)^n

lemma atom_eq (n i j : ℕ) (z v : ℝ) :
    atom n i j z v = mass0 n z v * exp (i*(-2*pval z v) + j*(-2*qval z v)) := by
  unfold atom smoothK mass0 susc
  rw [exp_add,exp_nat_mul,exp_nat_mul,one_div,one_div,one_div,mul_inv,mul_pow]
  ring

lemma blend_diag (n i : ℕ) (z v : ℝ) :
    blend n i i z v = mass0 n z v * exp (-2*v)^i := by
  unfold blend
  rw [atom_eq,←exp_nat_mul,show (i:ℝ)*(-2*pval z v)+i*(-2*qval z v)=i*(-2*v) by
    unfold pval qval;ring]
  ring

lemma blend_off (n i : ℕ) (hi : 0 < i) (z v : ℝ) :
    blend n (i-1) (i+1) z v = mass0 n z v * exp (-2*v)^i * (1+excess z v) := by
  unfold blend excess
  rw [atom_eq,atom_eq,←exp_nat_mul,cosh_eq,Nat.cast_sub hi,Nat.cast_one,Nat.cast_add,Nat.cast_one]
  rw [show ((i:ℝ)-1)*(-2*pval z v)+(i+1)*(-2*qval z v)=i*(-2*v)+2*z*v by
      unfold pval qval;ring,
    show ((i:ℝ)+1)*(-2*pval z v)+(i-1)*(-2*qval z v)=i*(-2*v)+-(2*z*v) by
      unfold pval qval;ring,exp_add,exp_add]
  ring

lemma rowBlend_eq (n i : ℕ) (z v : ℝ) :
    rowBlend n i z v = mass0 n z v * exp (-2*v)^i *
      ((1+excess z v) * bc 1 n i - excess z v * bc 0 n i) := by
  unfold rowBlend offCoeff
  rw [blend_diag,bc_zero,bc_one]
  by_cases h : i=0
  · simp only [if_pos h];ring
  · rw [blend_off n i (Nat.pos_of_ne_zero h),if_neg h]
    ring

lemma blend_coefficient {n i : ℕ} (hi : i ≤ n) :
    Integrable (sampled (rowBlend n i)) spaceVol ∧
    2*joint (rowBlend n i) = betaScale n ^ 2 * turan n i := by
  have h₁ := (blend_int hi hi).const_mul ((n.choose i:ℝ)^2)
  have h₂ : Integrable (fun a => offCoeff n i * sampled (blend n (i-1) (i+1)) a) spaceVol := by
    rcases hi.eq_or_lt with h|h
    · subst i
      simp [offCoeff]
    · exact (blend_int (by omega : i-1 ≤ n) h).const_mul _
  refine ⟨h₁.sub h₂,?_⟩
  change 2*(∫ a,(n.choose i:ℝ)^2 * sampled (blend n i i) a -
      offCoeff n i * sampled (blend n (i-1) (i+1)) a ∂spaceVol) = _
  rw [integral_sub h₁ h₂,integral_const_mul,integral_const_mul,mul_sub,
    mul_left_comm (2:ℝ) ((n.choose i:ℝ)^2),mul_left_comm (2:ℝ) (offCoeff n i)]
  unfold turan
  have h₃ : (n.choose i:ℝ)^2 * (2*joint (blend n i i)) = betaScale n^2 * coeff n i ^2 := by
    rw [blend_value hi hi,←sq,←mul_pow,beta_coeff,mul_pow]
  unfold joint at h₃
  rw [h₃,mul_sub,sub_right_inj]
  by_cases h : i=0
  · simp [h,offCoeff]
  unfold offCoeff
  rw [if_neg h,if_neg h]
  rcases hi.eq_or_lt with ht|ht
  · subst i
    have hz : coeff n (n+1) = 0 := by simp [coeff]
    simp [hz]
  · rw [show 2*(∫ a,sampled (blend n (i-1) (i+1)) a ∂spaceVol)=_ from
      blend_value (by omega : i-1 ≤ n) ht]
    rw [mul_mul_mul_comm,beta_coeff,beta_coeff]
    ring

lemma tilt_coords {x y : ℝ} (hx : |x| ≤ 1) (hxy : x = 1-2*y) (v : ℝ) :
    tilt y v * ((axis x v-1)/2) = exp (-2*v)*((x-1)/2) ∧
    tilt y v * ((axis x v+1)/2) = (x+1)/2 := by
  have hp : 0 < den x v := den_pos hx
  have he : tilt y v*axis x v = 1-y-y*exp (-2*v) := by
    rw [(tilt_form hxy v).1,axis,←(tilt_form hxy v).2]
    field_simp
  unfold tilt at *
  rw [hxy] at he ⊢
  constructor <;> linarith

lemma tilt_bern {n i : ℕ} (hi : i ≤ n) {x y : ℝ} (hx : |x| ≤ 1) (hxy : x = 1-2*y)
    (v : ℝ) : tilt y v ^ n * bern n i (axis x v) = exp (-2*v)^i * bern n i x := by
  have h := tilt_coords hx hxy v
  unfold bern
  rw [show tilt y v ^n = (tilt y v)^i*(tilt y v)^(n-i) by
    rw [←pow_add,Nat.add_sub_of_le hi],mul_mul_mul_comm,←mul_pow,←mul_pow,h.1,h.2,mul_pow]
  ring

def shell (n : ℕ) (x z v : ℝ) := adjMass n ((1-x)/2) z v * S n (axis x v) (excess z v)

lemma shell_eq (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) (z v : ℝ) :
    shell n x z v = ∑ i ∈ range (n+1), rowBlend n i z v * bern n i x := by
  unfold shell S
  rw [C_bern,L_bern]
  unfold frow
  rw [mul_sum,mul_sum,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  have ht := tilt_bern (Nat.le_of_lt_succ (mem_range.mp hi)) hx
    (by ring : x = 1-2*((1-x)/2)) v
  rw [rowBlend_eq]
  have hs : adjMass n ((1-x)/2) z v = mass0 n z v * tilt ((1-x)/2) v^n := by
    unfold adjMass mass0 W
    rw [mul_pow];ring
  rw [hs]
  linear_combination mass0 n z v*((1+excess z v)*bc 1 n i-excess z v*bc 0 n i)*ht

def liftTerms (n : ℕ) (f : ℕ → ℝ) (z v : ℝ) :=
  ∑ i ∈ range (n+1), rowBlend n i z v*f i
def evaluate (n : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), turan n i*f i
def rowB (n : ℕ) (x : ℝ) := evaluate n (fun i => bern n i x)
def rowD (n : ℕ) (x : ℝ) := evaluate n (fun i => deriv (bern n i) x)
def shellD (n : ℕ) (x : ℝ) := liftTerms n (fun i => deriv (bern n i) x)

lemma lift_joint (n : ℕ) (f : ℕ → ℝ) :
    Integrable (sampled (liftTerms n f)) spaceVol ∧
      2*joint (liftTerms n f) = betaScale n^2*evaluate n f := by
  have h (i : ℕ) (hi : i ∈ range (n+1)) :
      Integrable (fun a => sampled (rowBlend n i) a*f i) spaceVol :=
    (blend_coefficient (Nat.le_of_lt_succ (mem_range.mp hi))).1.mul_const _
  have he : sampled (liftTerms n f) = fun a => ∑ i ∈ range (n+1),sampled (rowBlend n i) a*f i := rfl
  unfold joint
  rw [he]
  refine ⟨integrable_finsetSum _ h,?_⟩
  unfold evaluate
  rw [integral_finsetSum _ h,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [integral_mul_const,←mul_assoc,←mul_assoc]
  exact congrArg (· * f i) (blend_coefficient (Nat.le_of_lt_succ (mem_range.mp hi))).2

lemma shell_joint (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    Integrable (sampled (shell n x)) spaceVol ∧
      2*joint (shell n x) = betaScale n^2*rowB n x := by
  have he : shell n x = liftTerms n (fun i => bern n i x) := by
    ext z v;exact shell_eq n hx z v
  rw [he]
  exact lift_joint n _

lemma shellD_joint (n : ℕ) (x : ℝ) :
    Integrable (sampled (shellD n x)) spaceVol ∧
      2*joint (shellD n x) = betaScale n^2*rowD n x := lift_joint n _

lemma bern_diff {n i : ℕ} (hi : i ≤ n) (x : ℝ) :
    HasDerivAt (bern n i) (deriv (bern n i) x) x := by
  obtain ⟨_,h,_⟩ := bern_deriv n i hi x
  rw [h.deriv]
  exact h

lemma rowB_diff (n : ℕ) (x : ℝ) : HasDerivAt (rowB n) (rowD n x) x := by
  unfold rowB rowD evaluate
  apply HasDerivAt.fun_sum (A:=fun i t => turan n i*bern n i t)
  intro i hi
  exact (bern_diff (Nat.le_of_lt_succ (mem_range.mp hi)) x).const_mul _

lemma shell_diff (n : ℕ) {x : ℝ} (hx : |x| < 1) (z v : ℝ) :
    HasDerivAt (fun t => shell n t z v) (shellD n x z v) x := by
  have h : HasDerivAt (fun t => liftTerms n (fun i => bern n i t) z v) (shellD n x z v) x := by
    apply HasDerivAt.fun_sum (A:=fun i t => rowBlend n i z v*bern n i t)
    intro i hi
    exact (bern_diff (Nat.le_of_lt_succ (mem_range.mp hi)) x).const_mul _
  apply h.congr_of_eventuallyEq
  filter_upwards [((isOpen_lt continuous_abs continuous_const).mem_nhds hx)] with t ht
  exact shell_eq n (le_of_lt ht) z v
#print axioms shell_joint
#print axioms shellD_joint
#print axioms shell_diff
end
end BorosMoll
