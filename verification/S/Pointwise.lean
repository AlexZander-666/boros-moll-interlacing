import Scalars

namespace BorosMoll
open Real Set
noncomputable section

def amplitude (n : ℕ) (x r : ℝ) := ‖jacVec (C n) (D n) x r (freq n) 0‖
def fieldVec (adj : Bool) (n : ℕ) (x r y z v : ℝ) :=
  if adj then rawNext n x r (axis x v) (excess z v) (W y z v)
  else rawSlope n (axis x v) (radius x r v) (excess z v) (stretch x v) v
def component (adj : Bool) (n : ℕ) (x r y z v : ℝ) :=
  fieldVec adj n x r y z v / (amplitude n x r : ℂ)
def boundJ (n : ℕ) (r z v : ℝ) := elim z v * (1+freq n*r/2)
def errVec (n : ℕ) (r y z v : ℝ) :=
  1.5*v+errP n r y z v + boundJ n r z v * (1+errP n r y z v) + elim z v
def adjMass (n : ℕ) (y z v : ℝ) :=
  jacobian (pval z v) * jacobian (qval z v) * (W y z v)^n
def reference (n : ℕ) (x r v : ℝ) := osc (freq n*r) v (Yn n x r 0)
def boundOne (n : ℕ) (r y z v : ℝ) :=
  exp (-(n*shape z)*v^2 - (2*n*y)*v + phaseDelta (n*shape z) (2*n*y) v + 3*v) *
    errVec n r y z v

lemma rawY_eq (n : ℕ) (x r v : ℝ) :
    rawY n (axis x v) (radius x r v) = jacVec (C n) (D n) x r (freq n) v := by
  apply Complex.ext <;> simp [rawY,v2,jacVec,neg_div]

lemma mat_triangle {Y J Z : ℂ} {p e g : ℝ}
    (h₀ : 0 ≤ p) (hj : ‖J-Y‖ ≤ e*‖Y‖) (hz : ‖Z-J‖ ≤ p*‖J‖+g*‖Y‖) :
    ‖Z-Y‖ ≤ (p + e*(1+p) + g)*‖Y‖ := by
  have h : ‖J‖ ≤ e*‖Y‖ + ‖Y‖ := by
    exact (norm_le_norm_sub_add J Y).trans (add_le_add_left hj _)
  have h₁ := (norm_sub_le_norm_sub_add_norm_sub Z J Y).trans (add_le_add hz hj)
  nlinarith only [h₁,mul_le_mul_of_nonneg_left h h₀]

lemma component_diff {n : ℕ} {x r y z v : ℝ} (adj : Bool) (hn : 513 ≤ n)
    (hx : 0 ≤ x) (hxy : x = 1-2*y) (hu : x^2+r^2=1) (hr : 0 < r)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ v) (hd : v ≤ 0.32) :
    ‖component adj n x r y z v - Yn n x r v‖ ≤
      (errP n r y z v + boundJ n r z v*(1+errP n r y z v)+elim z v)*‖Yn n x r v‖ := by
  have hn' : 0 < n := by omega
  have hf := freq_pos hn'
  have hh : x ≤ 1 := by linarith
  have hx' : |x| ≤ 1 := abs_le.mpr ⟨by linarith,hh⟩
  have hp : 0 ≤ errP n r y z v := by unfold errP shape; positivity
  have hq : 0 < den x v := den_pos hx'
  have hr' : 0 < radius x r v := div_pos hr hq
  have hrr : radius x r v ≤ r :=
    div_le_self hr.le ((one_le_cosh _).trans
      (le_add_of_nonneg_right (mul_nonneg hx (sinh_nonneg_iff.mpr hv))))
  have hU := axis_unit (v:=v) hu
  have he := excess_bound hz hz' hv hd
  let Y := rawY n (axis x v) (radius x r v)
  let J := rawJ n (axis x v) (radius x r v) (excess z v)
  have hj : ‖J-Y‖ ≤ boundJ n r z v*‖Y‖ := by
    apply (J_bound hn' hU hr'.le he.1).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul he.2 (by gcongr) (by positivity) (he.1.trans he.2)
  have hzq : ‖fieldVec adj n x r y z v - J‖ ≤ errP n r y z v*‖J‖+elim z v*‖Y‖ := by
    cases adj
    · exact (slope_bound hp (slope_P hn hx hxy hu hr hy hv)).trans
        (le_add_of_nonneg_right (mul_nonneg (he.1.trans he.2) (norm_nonneg _)))
    · exact (next_bound hn' hr hU he.1 (weight_moves hx' hxy hr hy hz hz' hv).1
        (next_P hn hx' hxy hr hy hz hz' hv)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right he.2 (norm_nonneg _)))
  have hs := mat_triangle hp hj hzq
  unfold Y at hs
  rw [rawY_eq] at hs
  unfold component amplitude Yn
  rw [←sub_div,norm_div,norm_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hs (norm_nonneg _)

theorem point_error {n : ℕ} {x r y z v : ℝ} (adj : Bool) (hn : 513 ≤ n)
    (hx : 0 ≤ x) (hxy : x = 1-2*y) (hu : x^2+r^2=1) (hr : 0 < r)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ v) (hd : v ≤ 0.32) :
    ‖component adj n x r y z v - exp (-1.5*log (stretch x v)) •
      reference n x r (travel x v)‖ ≤ exp (3*v) * errVec n r y z v := by
  have h := component_diff adj hn hx hxy hu hr hy hz hz' hv hd
  obtain ⟨h₁,_,h₂⟩ := normalized_flow hr (by omega : 0 < n) hu hv
  have hp : 0 ≤ errP n r y z v := by
    have hf := freq_pos (n:=n) (by omega)
    unfold errP shape; positivity
  have he : 0 ≤ elim z v := by unfold elim; positivity
  have hb : 0 ≤ boundJ n r z v := by
    have hf := freq_pos (n:=n) (by omega)
    unfold boundJ; positivity
  rw [Complex.real_smul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Yn n x r v) _).trans
  apply (add_le_add (h.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) h₂).trans
  unfold errVec
  exact le_of_eq (by ring)

lemma mass_relation {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) (n : ℕ) (x z v : ℝ) :
    massF n x y z v = adjMass n y z v * exp (-1.5*log (stretch x v)) := by
  have ht := tilt_pos hy hy' v
  have hp : 0 < cosh (pval z v) := cosh_pos _
  have hq : 0 < cosh (qval z v) := cosh_pos _
  have hW : 0 < W y z v := by unfold W susc; positivity
  have he : log (W y z v) =
      log (tilt y v)-2*log (cosh (pval z v))-2*log (cosh (qval z v)) := by
    unfold W susc
    rw [log_mul (by positivity) ht.ne',one_div,log_inv,log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    push_cast
    ring
  unfold adjMass
  rw [← exp_log (pow_pos hW n),log_pow,he,mul_assoc (jacobian _ * jacobian _),
      ←exp_add,neg_mul,←sub_eq_add_neg]
  rfl

lemma mass_upper {y z v : ℝ} (n : ℕ)
    (hy : 0 ≤ y) (hy' : y < 1) (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ v) :
    0 < adjMass n y z v ∧ adjMass n y z v ≤
      exp (-(n*shape z)*v^2-(2*n*y)*v+phaseDelta (n*shape z) (2*n*y) v) := by
  have he : pval z v^2 + qval z v^2 = shape z*v^2 := by unfold pval qval shape; ring
  have hp : 0 ≤ pval z v := by unfold pval; positivity
  have hq : 0 ≤ qval z v := div_nonneg (mul_nonneg (sub_nonneg.mpr hz') hv) (by norm_num)
  have hm := density_log (n:=(n:ℝ)) (by positivity) (by norm_num : (0:ℝ) ≤ 0)
    (by norm_num) hp hq hy hy' hv (by unfold shape; nlinarith) he
  change 0 < massF n 0 y z v ∧ _ at hm
  have hu : log (massF n 0 y z v) ≤ _ := hm.2.2
  have ht := hm.1
  rw [mass_relation hy hy'] at hu ht
  have hs := pos_of_mul_pos_left ht (exp_pos _).le
  rw [log_mul hs.ne' (exp_pos _).ne',log_exp] at hu
  refine ⟨hs,?_⟩
  rw [←log_le_log_iff hs (exp_pos _),log_exp]
  linarith

theorem first_bound {n : ℕ} {x r y z v : ℝ} (adj : Bool) (hn : 513 ≤ n)
    (hx : 0 ≤ x) (hxy : x = 1-2*y) (hu : x^2+r^2=1) (hr : 0 < r)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ v) (hd : v ≤ 0.32) :
    ‖adjMass n y z v • component adj n x r y z v -
      massF n x y z v • reference n x r (travel x v)‖ ≤ boundOne n r y z v := by
  have hy' : y < 1 := by linarith
  obtain ⟨hp,hb⟩ := mass_upper n hy hy' hz hz' hv
  rw [mass_relation hy hy',mul_smul,←smul_sub,norm_smul,Real.norm_of_nonneg hp.le,
    boundOne,exp_add,mul_assoc]
  exact mul_le_mul hb (point_error adj hn hx hxy hu hr hy hz hz' hv hd)
    (norm_nonneg _) (exp_pos _).le

#print axioms first_bound
end
end BorosMoll
