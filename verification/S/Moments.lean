import Reduction
import Mathlib.Data.Nat.Choose.Central
namespace BorosMoll
open Real Finset Set MeasureTheory
noncomputable section

def momentTerm (n k : ℕ) (t : ℝ) := t^(2*k)*(1-t^2)^(2*n-k)
def moment (n k : ℕ) := ∫ t in (0:ℝ)..1, momentTerm n k t

lemma moment_deriv {n k : ℕ} (hk : k < n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s^(2*k+1)*(1-s^2)^(2*n-k))
      ((2*k+1:ℝ)*momentTerm n k t - 2*(2*n-k:ℝ)*momentTerm n (k+1) t) t := by
  have h := ((hasDerivAt_id' t).pow (2*k+1)).mul
    (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id' t).pow 2)).pow (2*n-k))
  convert h using 1 <;> try rfl
  unfold momentTerm
  simp only [Pi.pow_apply,Pi.sub_apply,Nat.add_sub_cancel,Nat.reduceSub,Nat.cast_sub (by omega : k ≤ 2*n),
    show 2*n-k-1=2*n-(k+1) by omega,show 2*(k+1)=2*k+1+1 by omega]
  push_cast
  rw [pow_succ t (2*k+1)]
  ring

lemma moment_rel {n k : ℕ} (hk : k < n) :
    (2*k+1:ℝ)*moment n k = 2*(2*n-k:ℝ)*moment n (k+1) := by
  have hc (i : ℕ) : Continuous (momentTerm n i) := by unfold momentTerm;fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _ => moment_deriv hk t)
    ((((hc k).intervalIntegrable _ _).const_mul _).sub
      (((hc (k+1)).intervalIntegrable _ _).const_mul _))
  rw [intervalIntegral.integral_sub (((hc k).intervalIntegrable _ _).const_mul _)
      (((hc (k+1)).intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  have h : 2*n-k ≠ 0 := by omega
  simpa [h,moment,sub_eq_zero] using he

lemma choose_rel (a k : ℕ) :
    (k+1:ℝ) * a.choose (k+1) = (a-k:ℝ)*a.choose k := by
  have h₁ := congrArg (Nat.cast (R:=ℝ)) (Nat.add_one_mul_choose_eq a k)
  rw [Nat.choose_succ_succ] at h₁
  push_cast at h₁
  simp only [Nat.succ_eq_add_one] at h₁
  linarith

lemma moment_exact {n k : ℕ} (hk : k ≤ n) :
    4^k * moment n k * (2*n).choose k = moment n 0 * Nat.centralBinom k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hj : k < n := hk
    have hm := moment_rel hj
    have hC := choose_rel (2*n) k
    push_cast at hC
    have hB := congrArg (Nat.cast (R:=ℝ)) (Nat.succ_mul_centralBinom_succ k)
    push_cast at hB
    apply mul_left_cancel₀ (show (k+1:ℝ) ≠ 0 by positivity)
    calc
      _ = 4^k * 4 * moment n (k+1) * ((k+1:ℝ)*(2*n).choose (k+1)) := by rw [pow_succ];ring
      _ = 4^k * 2 * (2*(2*n-k:ℝ)*moment n (k+1)) * (2*n).choose k := by rw [hC];ring
      _ = 2 * (2*k+1:ℝ) * (4^k * moment n k * (2*n).choose k) := by rw [←hm];ring
      _ = _ := by rw [ih hj.le,←mul_assoc _ (moment n 0),mul_comm _ (moment n 0),mul_assoc,←hB];ring

def betaTerm (n i : ℕ) (t : ℝ) := (1-t^2)^(n+i)*(1+t^2)^(n-i)
def betaMoment (n i : ℕ) := 2*(∫ t in (0:ℝ)..1, betaTerm n i t)

lemma beta_expand {n i : ℕ} (hi : i ≤ n) (t : ℝ) :
    betaTerm n i t = ∑ k ∈ range (n-i+1), ((n-i).choose k:ℝ)*2^k*momentTerm n k t := by
  unfold betaTerm momentTerm
  rw [show 1+t^2 = 2*t^2+(1-t^2) by ring,add_pow,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hs : k ≤ n-i := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [show 2*n-k = n+i+(n-i-k) by omega,pow_add,mul_pow,←pow_mul]
  ring

lemma beta_sum {n i : ℕ} (hi : i ≤ n) :
    betaMoment n i = 2*∑ k ∈ range (n-i+1), ((n-i).choose k:ℝ)*2^k*moment n k := by
  unfold betaMoment moment
  simp_rw [beta_expand hi]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
  · intro k _
    apply Continuous.intervalIntegrable
    unfold momentTerm
    fun_prop

lemma beta_choose {n i k : ℕ} :
    (n.choose i:ℝ) * (n-i).choose k = (n.choose k:ℝ)*(n-k).choose i := by
  have h₁ := Nat.choose_mul (n:=n) (k:=i+k) (s:=i) (by omega)
  have h₂ := Nat.choose_mul (n:=n) (k:=i+k) (s:=k) (by omega)
  rw [Nat.add_sub_cancel_left] at h₁
  rw [Nat.add_sub_cancel] at h₂
  have he := Nat.choose_symm (by omega : i ≤ i+k)
  rw [Nat.add_sub_cancel_left] at he
  exact_mod_cast (by rw [←h₁,←h₂,he] : n.choose i * (n-i).choose k = n.choose k*(n-k).choose i)

lemma beta_link {n i k : ℕ} (hi : i ≤ n) (hk : k ≤ n-i) :
    2^(n:ℕ) * ((n.choose i:ℝ) * (Nat.centralBinom n:ℝ)) *
        (((n-i).choose k:ℝ)*2^k*moment n k) =
      moment n 0 * (2^(n-k:ℕ) * ((2*n-2*(n-k)).choose (n-(n-k)):ℝ) *
        ((n+(n-k)).choose (n-k):ℝ) * (n-k).choose i) := by
  have hk' : k ≤ n := by omega
  have hB := congrArg (Nat.cast (R:=ℝ))
    (Nat.choose_mul (n:=2*n) (k:=n) (s:=k) hk')
  push_cast at hB
  have hp : (2:ℝ)^n = 2^(n-k)*2^k := by rw [←pow_add,Nat.sub_add_cancel hk']
  rw [show 2*n-2*(n-k)=2*k by omega,show n-(n-k)=k by omega,
    show n+(n-k)=2*n-k by omega,← Nat.centralBinom_eq_two_mul_choose]
  calc
    _ = 2^(n-k) * (4^k:ℝ)*moment n k *
        ((Nat.centralBinom n:ℝ)*((n.choose i:ℝ)*(n-i).choose k)) := by
      rw [hp,show (4:ℝ)^k=2^k*2^k by rw [←mul_pow];norm_num]
      ring
    _ = 2^(n-k) * (4^k*moment n k*(2*n).choose k:ℝ) *
        ((2*n-k).choose (n-k):ℝ)*(n-k).choose i := by
      rw [beta_choose,Nat.centralBinom_eq_two_mul_choose,←mul_assoc ((2*n).choose n:ℝ),hB]
      ring
    _ = _ := by rw [moment_exact hk']; ring

lemma beta_relation {n i : ℕ} (hi : i ≤ n) :
    2^n*((n.choose i:ℝ)*(Nat.centralBinom n:ℝ))*betaMoment n i =
      2*moment n 0 * (4^n*coeff n i) := by
  rw [beta_sum hi,coeff,mul_div_cancel₀ _ (by positivity)]
  rw [mul_left_comm _ (2:ℝ),mul_assoc (2:ℝ),mul_sum]
  apply congrArg ((2:ℝ)*·)
  rw [mul_sum]
  refine Finset.sum_bij (fun k _ => n-k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_range,Finset.mem_Icc] at *
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_range] at ha hb
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨n-j,Finset.mem_range.mpr (by omega),by omega⟩
  · intro k hk
    exact beta_link hi (Nat.le_of_lt_succ (Finset.mem_range.mp hk))


def betaScale (n : ℕ) := 2*moment n 0*4^n/(2^n*(Nat.centralBinom n:ℝ))

lemma betaScale_pos (n : ℕ) : 0 < betaScale n := by
  have hp : 0 < moment n 0 := by
    apply intervalIntegral.integral_pos zero_lt_one
    · exact (show Continuous (momentTerm n 0) by unfold momentTerm;fun_prop).continuousOn
    · intro t ht
      have h : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
      have := ht.1
      unfold momentTerm;positivity
    · exact ⟨0,left_mem_Icc.mpr zero_le_one,by simp [momentTerm]⟩
  have hb : 0 < (Nat.centralBinom n:ℝ) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 2*n)
  unfold betaScale
  positivity

theorem beta_coeff (n i : ℕ) :
    n.choose i * betaMoment n i = betaScale n * coeff n i := by
  by_cases hi : i ≤ n
  · have hb : 0 < (Nat.centralBinom n:ℝ) := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact_mod_cast Nat.choose_pos (by omega : n ≤ 2*n)
    unfold betaScale
    field_simp
    linear_combination beta_relation hi
  · have he : Finset.Icc i n = ∅ := Finset.Icc_eq_empty (by omega)
    simp [coeff,Nat.choose_eq_zero_of_lt (by omega : n < i),he]

#print axioms beta_coeff
#print axioms betaScale_pos
end
end BorosMoll
