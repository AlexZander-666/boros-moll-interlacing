import Tail

namespace BorosMoll
open Real Set MeasureTheory
noncomputable section

structure Edge (n : ℕ) (x r y z : ℝ) : Prop where
  hn : 513 ≤ n
  hxy : x = 1-2*y
  hu : x^2+r^2=1
  hr : 0 < r
  hnr : 1.99 < n*r
  hy : 1/4 ≤ y
  hY : y < 1
  hz : 0 ≤ z
  hZ : z ≤ 1

def width (n : ℕ) (y : ℝ) := 1/(2*n*y)
def wave (n : ℕ) (r y : ℝ) := freq n*r*width n y
def inverse (n : ℕ) (r : ℝ) := 1/(n*r)
def loss (n : ℕ) (r : ℝ) := 0.006+1.085*inverse n r
def rate (n : ℕ) (y v : ℝ) := 2*n*y*v

namespace Edge
variable {n : ℕ} {x r y z : ℝ} (H : Edge n x r y z)
include H

lemma nt : 513 ≤ (n:ℝ) := by exact_mod_cast H.hn
lemma np : 0 < (n:ℝ) := by linarith [H.nt]
lemma ni : 0 < n := by have := H.hn; omega
lemma yp : 0 < y := by linarith [H.hy]
lemma xa : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [H.hxy,H.hy,H.hY]
lemma r2 : r^2 = 4*y*(1-y) := by nlinarith [H.hu,H.hxy,congrArg (· ^ 2) H.hxy]
lemma fn : 0 < freq n := freq_pos H.ni
lemma width_pos : 0 < width n y := by
  have := H.np
  have := H.yp
  unfold width; positivity
lemma width_le : width n y ≤ 0.0039 := by
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) H.np) H.yp)).mpr
  nlinarith [H.nt,H.hy]
lemma width_mul : (n:ℝ)*width n y ≤ 2 := by
  unfold width
  have h := H.np
  have h' := H.yp
  field_simp
  linarith [H.hy]
lemma rate_small {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ rate n y v ∧ width n y * rate n y v = v ∧ v ≤ 0.0039 * rate n y v := by
  have h := H.np
  have h' := H.yp
  have hp : 0 ≤ rate n y v := mul_nonneg (by positivity : 0 ≤ 2*n*y) hv
  have he : width n y * rate n y v = v := by unfold width rate; field_simp
  exact ⟨hp,he,by linarith [mul_le_mul_of_nonneg_right H.width_le hp]⟩
lemma inverse_pos : 0 < inverse n r := one_div_pos.mpr (mul_pos H.np H.hr)
lemma inverse_le : inverse n r < 0.51 := by
  apply (div_lt_iff₀ (mul_pos H.np H.hr)).mpr
  linarith [H.hnr]
lemma inverse_far (hy : y ≤ 0.9) : inverse n r < 0.0033 := by
  apply (div_lt_iff₀ (mul_pos H.np H.hr)).mpr
  have hr' : 0.6 ≤ r := by nlinarith [H.r2,H.hr,H.hy]
  nlinarith [H.nt]
lemma loss_pos : 0 < loss n r := by unfold loss; linarith [H.inverse_pos]
lemma wave_pos : 0 < wave n r y := mul_pos (mul_pos H.fn H.hr) H.width_pos
lemma wave_sq : wave n r y ^ 2 * (n:ℝ) * y = ((n:ℝ)+3)*(1-y) := by
  have := H.np
  have := H.yp
  unfold wave width
  rw [mul_pow,mul_pow,freq_sq,H.r2]
  field_simp
  ring
lemma wave_le : wave n r y < 1.74 := by
  have h : wave n r y ^2 * (n:ℝ) * y < 1.74^2 * (n:ℝ)*y := by
    rw [H.wave_sq]; nlinarith [H.nt,H.hy]
  have h' := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right h H.yp.le) H.np.le
  nlinarith
lemma wave_near (hy : 0.9 ≤ y) : wave n r y < 0.34 := by
  have h : wave n r y ^2 * (n:ℝ) * y < 0.34^2 * (n:ℝ)*y := by
    rw [H.wave_sq]; nlinarith [H.nt]
  have h' := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right h H.yp.le) H.np.le
  nlinarith

lemma tiny_E {v : ℝ} (hv : 0 ≤ v) (hd : v ≤ 0.32) :
    excess z v ≤ 0.00004*(rate n y v)^2 ∧
    excess z v * (1+freq n*radius x r v/2) ≤ 0.0083*(rate n y v)^2 := by
  have hu := axis_unit (v:=v) H.hu
  have hR : 0 < radius x r v := div_pos H.hr (den_pos H.xa)
  have hR' : radius x r v ≤ 1 := by nlinarith [sq_nonneg (axis x v)]
  obtain ⟨he,he'⟩ := excess_bound H.hz H.hZ hv hd
  have hE : excess z v ≤ 2.08 * v^2 := by
    unfold elim at he'
    exact he'.trans (mul_le_mul_of_nonneg_right (by nlinarith [H.hz,H.hZ]) (sq_nonneg _))
  obtain ⟨ha,hb,hc⟩ := H.rate_small hv
  have hfv : freq n*v ≤ 2.006*rate n y v := by
    have hw : (n:ℝ)*v ≤ 2*rate n y v := by
      have hj := mul_le_mul_of_nonneg_right H.width_mul ha
      rwa [mul_assoc,hb] at hj
    nlinarith [(freq_upper H.hn).1]
  have hf := H.fn
  constructor
  · nlinarith [pow_le_pow_left₀ hv hc 2,sq_nonneg (rate n y v)]
  · apply (mul_le_mul hE (show 1+freq n*radius x r v/2 ≤ 1+freq n/2 by nlinarith)
      (by positivity) (by positivity)).trans
    nlinarith only [pow_le_pow_left₀ hv hc 2, sq_nonneg (rate n y v),
      mul_le_mul hfv hc hv (by positivity)]

lemma edge_stretch {v a : ℝ} (hv : 0 ≤ v) (hd : v ≤ 0.32) (ha : 1 ≤ a)
    (ha' : 1 ≤ a*(1-v)) : |stretch x v-1| ≤ a*v := by
  have h₁ := stretch_abs H.xa hv
  have h₂ : 0 < 1-v := by linarith
  have h₃ : exp v ≤ 1/(1-v) := by
    have h := one_div_le_one_div_of_le h₂ (one_sub_le_exp_neg v)
    simpa [exp_neg] using h
  rw [abs_le]
  constructor
  · nlinarith [one_sub_le_exp_neg v]
  · apply (sub_le_sub_right (h₁.2.trans h₃) 1).trans
    rw [sub_le_iff_le_add,div_le_iff₀ h₂]
    nlinarith [mul_le_mul_of_nonneg_right ha' hv]

lemma edge_slope {v a b : ℝ} (hv : 0 ≤ v) (hd : v ≤ 0.32) (ha : 1 ≤ a)
    (ha' : 1 ≤ a*(1-v)) (hb : a^2+1.019^2 ≤ b^2) :
    (stretch x v-1)^2 + ((n:ℝ)/freq n * radius x r v*sinh v)^2 ≤ (b*v)^2 := by
  have hU := axis_unit (v:=v) H.hu
  have hR : 0 < radius x r v := div_pos H.hr (den_pos H.xa)
  have hR' : radius x r v ≤ 1 := by nlinarith [sq_nonneg (axis x v)]
  have hs := H.edge_stretch hv hd ha ha'
  have hx := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hx
  have hf := H.fn
  have h₁ : (n:ℝ)/freq n * radius x r v * sinh v ≤ 1.019*v := by
    have h := (le_abs_self _).trans (freq_bounds H.ni).1
    exact (mul_le_of_le_one_left (sinh_nonneg_iff.mpr hv) (mul_le_one₀ h hR.le hR')).trans
      (short_sinh hv hd)
  have h₂ := sinh_nonneg_iff.mpr hv
  have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
  nlinarith only [hx,h₃,mul_le_mul_of_nonneg_right hb (sq_nonneg v)]

lemma next_edge {v : ℝ} (hv : 0 ≤ v) :
    |W y z v * (radius x r v/r)-1| +
      |((n+3:ℝ)/freq n)*((W y z v*axis x v-x)/r)| ≤
      (0.0039*(1+v)+1.003*inverse n r*(1+2*v))*rate n y v := by
  have hr := H.hr
  obtain ⟨_,h₁,h₂⟩ := weight_moves H.xa H.hxy hr H.yp.le H.hz H.hZ hv
  obtain ⟨ha,hb,hc⟩ := H.rate_small hv
  have hf := H.fn
  have hn := H.np
  have hs : shape z ≤ 1 := by unfold shape; nlinarith [H.hz,H.hZ]
  have h₃ : (n+3:ℝ)/freq n ≤ 1.003 := by
    rw [div_le_iff₀ hf]
    nlinarith [freq_sq n,H.nt]
  have h₄ : |W y z v*axis x v-x| / r ≤ inverse n r*(1+2*v)*rate n y v := by
    unfold inverse rate
    apply (div_le_div_of_nonneg_right h₂ hr.le).trans
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg v),
      mul_le_mul_of_nonneg_right H.hy (sq_nonneg v)]
  rw [abs_mul,abs_of_pos (by positivity : 0 < (n+3:ℝ)/freq n),abs_div,abs_of_pos hr,add_mul,
    mul_assoc 1.003, mul_assoc 1.003]
  apply add_le_add _ (mul_le_mul h₃ h₄ (by positivity) (by norm_num))
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg v),mul_le_mul_of_nonneg_right hc hv]

lemma edge_component {v p a b : ℝ} (adj : Bool) (hv : 0 ≤ v) (hd : v ≤ 0.32)
    (ha : 1 ≤ a) (ha' : 1 ≤ a*(1-v)) (hb : a^2+1.019^2 ≤ b^2) (hb' : 0 ≤ b)
    (hp : b*v ≤ p) (hp' : (0.0039*(1+v)+1.003*inverse n r*(1+2*v))*rate n y v ≤ p) :
    ‖component adj n x r y z v - Yn n x r v‖ ≤
      (p + 0.0083*(rate n y v)^2*(1+p)+0.00004*(rate n y v)^2)*‖Yn n x r v‖ := by
  have h₀ := (mul_nonneg hb' hv).trans hp
  have hr' : 0 < radius x r v := div_pos H.hr (den_pos H.xa)
  have hU := axis_unit (v:=v) H.hu
  have he := excess_bound H.hz H.hZ hv hd
  have hE := H.tiny_E hv hd
  let Y := rawY n (axis x v) (radius x r v)
  let J := rawJ n (axis x v) (radius x r v) (excess z v)
  have hj : ‖J-Y‖ ≤ 0.0083*(rate n y v)^2*‖Y‖ :=
    (J_bound H.ni hU hr'.le he.1).trans (mul_le_mul_of_nonneg_right hE.2 (norm_nonneg _))
  have hzq : ‖fieldVec adj n x r y z v - J‖ ≤ p*‖J‖+0.00004*(rate n y v)^2*‖Y‖ := by
    cases adj
    · exact (slope_bound h₀ ((H.edge_slope hv hd ha ha' hb).trans
        (pow_le_pow_left₀ (mul_nonneg hb' hv) hp 2))).trans (le_add_of_nonneg_right (by positivity))
    · exact (next_bound H.ni H.hr hU he.1
        (weight_moves H.xa H.hxy H.hr H.yp.le H.hz H.hZ hv).1
        ((H.next_edge hv).trans hp')).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hE.1 (norm_nonneg _)))
  have hs := mat_triangle h₀ hj hzq
  unfold Y at hs
  rw [rawY_eq] at hs
  unfold component amplitude Yn
  rw [←sub_div,norm_div,norm_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hs (norm_nonneg _)

lemma near_component {v : ℝ} (adj : Bool) (hv : 0 ≤ v) (hd : v ≤ 0.04) :
    ‖component adj n x r y z v - Yn n x r v‖ ≤
      (loss n r*rate n y v + 0.0083*(rate n y v)^2*(1+loss n r*rate n y v)+
        0.00004*(rate n y v)^2)*‖Yn n x r v‖ := by
  obtain ⟨hu,_,hc⟩ := H.rate_small hv
  have hi := H.inverse_pos
  apply H.edge_component adj hv (by linarith) (a:=1.05) (b:=1.5)
    (by norm_num) (by linarith) (by norm_num) (by norm_num)
  · unfold loss; nlinarith
  · apply mul_le_mul_of_nonneg_right _ hu
    unfold loss
    nlinarith

lemma mid_component {v : ℝ} (adj : Bool) (hv : 0 ≤ v) (hd : v ≤ 0.32) :
    ‖component adj n x r y z v - Yn n x r v‖ ≤
      (0.85*rate n y v + 0.0083*(rate n y v)^2*(1+0.85*rate n y v)+
        0.00004*(rate n y v)^2)*‖Yn n x r v‖ := by
  obtain ⟨hu,_,hc⟩ := H.rate_small hv
  have hi := H.inverse_pos
  apply H.edge_component adj hv hd (a:=1.5) (b:=2)
    (by norm_num) (by linarith) (by norm_num) (by norm_num)
  · linarith
  · apply mul_le_mul_of_nonneg_right _ hu
    nlinarith [H.inverse_le]

#print axioms near_component
#print axioms mid_component
end Edge
end
end BorosMoll
