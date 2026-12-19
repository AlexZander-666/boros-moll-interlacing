import ModelBound

namespace BorosMoll.Dual
open Real Set MeasureTheory intervalIntegral
noncomputable section

def poly (a b c d e u : ℝ) := a+b*u+c*u^2+d*u^3+e*u^4
def slope (a b c d e g l u : ℝ) :=
  (2*g*u+l)*poly a b c d e u-(b+2*c*u+3*d*u^2+4*e*u^3)
def weight (g l u : ℝ) := exp (-g*u^2-l*u)

lemma tail_deriv (a b c d e g l u : ℝ) :
    HasDerivAt (fun t => -(weight g l t * poly a b c d e t))
      (weight g l u * slope a b c d e g l u) u := by
  have h := (((hasDerivAt_id' u).pow 2).const_mul (-g)).sub ((hasDerivAt_id' u).const_mul l)
  have ha := (hasDerivAt_const u a).add ((hasDerivAt_id' u).const_mul b)
  have hb := ha.add (((hasDerivAt_id' u).pow 2).const_mul c)
  have hc := hb.add (((hasDerivAt_id' u).pow 3).const_mul d)
  have hd := hc.add (((hasDerivAt_id' u).pow 4).const_mul e)
  convert (h.exp.mul hd).neg using 1 <;> try rfl
  simp only [slope,poly,weight]
  norm_num
  ring

lemma poly_late {a b c d e : ℝ} (he : 0 < e) (T : ℝ) :
    ∃ H, T ≤ H ∧ 0 ≤ poly a b c d e H := by
  let H := max (max T 1) ((|a|+|b|+|c|+|d|)/e)
  have hH : 1 ≤ H := le_trans (le_max_right _ _) (le_max_left _ _)
  have h : |a|+|b|+|c|+|d| ≤ H*e := (div_le_iff₀ he).mp (le_max_right _ _)
  refine ⟨H,le_trans (le_max_left _ _) (le_max_left _ _),?_⟩
  have hp : 0 ≤ H := by linarith
  have h₂ : H ≤ H^2 := by nlinarith
  have h₃ : H^2 ≤ H^3 := by nlinarith
  have hu := mul_le_mul_of_nonneg_right h (pow_nonneg hp 3)
  unfold poly
  linarith only [hu,neg_le_abs a, mul_le_mul_of_nonneg_left (hH.trans (h₂.trans h₃)) (abs_nonneg a),
    mul_le_mul_of_nonneg_right (neg_le_abs b) hp,
    mul_le_mul_of_nonneg_left (h₂.trans h₃) (abs_nonneg b),
    mul_le_mul_of_nonneg_right (neg_le_abs c) (sq_nonneg H),mul_le_mul_of_nonneg_left h₃ (abs_nonneg c),
    mul_le_mul_of_nonneg_right (neg_le_abs d) (pow_nonneg hp 3)]

lemma integral_bound {a b c d e g l T : ℝ} (he : 0 < e) (hT : 0 ≤ T)
    (hp : ∀ u : ℝ, 0 ≤ u → 0 ≤ slope a b c d e g l u) :
    (∫ u in (0:ℝ)..T, weight g l u * slope a b c d e g l u) ≤ a := by
  obtain ⟨H,hTH,hH⟩ := poly_late (a:=a) (b:=b) (c:=c) (d:=d) he T
  have hc : Continuous (fun u => weight g l u * slope a b c d e g l u) := by
    unfold weight slope poly;fun_prop
  have hh : 0 ≤ (∫ u in T..H, weight g l u * slope a b c d e g l u) :=
    integral_nonneg hTH (fun u hu => mul_nonneg (exp_pos _).le (hp _ (hT.trans hu.1)))
  have hj := integral_add_adjacent_intervals (hc.intervalIntegrable (μ:=volume) 0 T)
    (hc.intervalIntegrable T H)
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => tail_deriv a b c d e g l u)
    (hc.intervalIntegrable 0 H)] at hj
  have hz : weight g l 0 * poly a b c d e 0 = a := by simp [weight,poly]
  rw [hz] at hj
  linarith [mul_nonneg (by unfold weight; positivity : 0 ≤ weight g l H) hH]

#print axioms integral_bound
end
end BorosMoll.Dual
