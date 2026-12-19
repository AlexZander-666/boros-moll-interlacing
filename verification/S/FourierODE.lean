import Unpack
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace BorosMoll
open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section

def gau (c b k u : ℝ) :=
  Complex.exp (↑(-c*u^2-b*u) + ↑(k*u)*Complex.I)
def fourier (c b k : ℝ) := ∫ u in Ioi (0:ℝ), gau c b k u
def gauK (c b k u : ℝ) := ↑u * Complex.I * gau c b k u
def gauU (c b k u : ℝ) :=
  (2*(c:ℂ)*Complex.I) * gauK c b k u + (-(b:ℂ)+k*Complex.I)*gau c b k u

lemma gau_norm (c b k u : ℝ) : ‖gau c b k u‖ = exp (-c*u^2-b*u) := by
  simp [gau,Complex.norm_exp,sq]

lemma gau_integrable {c : ℝ} (hc : 0 < c) (b k : ℝ) :
    IntegrableOn (gau c b k) (Ioi 0) := by
  have h := weight_integrable (B:=b+2.5) hc
  have he : Continuous (gau c b k) := by unfold gau;fun_prop
  apply Integrable.mono' h.integrableOn he.aestronglyMeasurable
  apply Eventually.of_forall
  intro u
  rw [gau_norm,phaseWeight]
  exact le_of_eq (by ring_nf)

lemma gau_majorant {c : ℝ} (hc : 0 < c) (b u : ℝ) :
    exp (-c*u^2-b*u) ≤ exp (b^2/(2*c))*exp (-(c/2)*u^2) := by
  rw [←exp_add,exp_le_exp]
  field_simp
  nlinarith [sq_nonneg (c*u+b)]

lemma gau_limit {c : ℝ} (hc : 0 < c) (b k : ℝ) : Tendsto (gau c b k) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun u : ℝ => exp (-(c/2)*u^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop_of_neg
      (by linarith : -(c/2) < 0))
  have h := ht.const_mul (exp (b^2/(2*c)))
  rw [mul_zero] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun u => by rw [gau_norm]; exact gau_majorant hc b u) h

lemma gau_kdiff (c b k u : ℝ) : HasDerivAt (fun t => gau c b t u) (gauK c b k u) k := by
  have he := (((hasDerivAt_id' k).mul_const u).ofReal_comp.mul_const Complex.I).const_add
    ((-c*u^2-b*u:ℝ):ℂ)
  convert he.cexp using 1 <;> try rfl
  unfold gauK gau
  simp
  ring

lemma gau_udiff (c b k u : ℝ) : HasDerivAt (gau c b k) (gauU c b k u) u := by
  have h₁ := (((hasDerivAt_id' u).pow 2).const_mul (-c)).sub ((hasDerivAt_id' u).const_mul b)
  have h₂ := ((hasDerivAt_id' u).const_mul k).ofReal_comp.mul_const Complex.I
  convert (h₁.ofReal_comp.add h₂).cexp using 1 <;> try rfl
  unfold gauU gauK gau
  simp
  ring_nf
  simp [Complex.I_sq]

lemma gau_diff_under {c : ℝ} (hc : 0 < c) (b k : ℝ) :
    IntegrableOn (gauK c b k) (Ioi 0) ∧
      HasDerivAt (fourier c b) (∫ u in Ioi (0:ℝ), gauK c b k u) k := by
  let G (u : ℝ) := exp (b^2/(2*c)) * (u * exp (-(c/2)*u^2))
  have hg : IntegrableOn G (Ioi 0) :=
    ((integrable_mul_exp_neg_mul_sq (by linarith : 0 < c/2)).const_mul _).integrableOn
  have hf (t : ℝ) : Continuous (gau c b t) := by unfold gau;fun_prop
  have hd : Continuous (gauK c b k) := by unfold gauK;fun_prop
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=gau c b) (F':=gauK c b)
    (univ_mem : univ ∈ 𝓝 k) (Eventually.of_forall (fun t => (hf t).aestronglyMeasurable))
    (gau_integrable hc b k) hd.aestronglyMeasurable _ hg
    (Eventually.of_forall (fun u t _ => gau_kdiff c b t u))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  intro t _
  rw [gauK,norm_mul,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,
    Real.norm_of_nonneg (le_of_lt hu),gau_norm]
  unfold G
  rw [mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (gau_majorant hc b u) (le_of_lt hu)

theorem fourier_ode {c : ℝ} (hc : 0 < c) (b k : ℝ) :
    HasDerivAt (fourier c b)
      ((Complex.I - (k+b*Complex.I)*fourier c b k)/(2*c)) k := by
  obtain ⟨hi,hd⟩ := gau_diff_under hc b k
  have hj := gau_integrable hc b k
  have hu : IntegrableOn (gauU c b k) (Ioi 0) :=
    (hi.const_mul (2*(c:ℂ)*Complex.I)).add (hj.const_mul (-(b:ℂ)+k*Complex.I))
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => gau_udiff c b k u) hu (gau_limit hc b k)
  have h₀ : gau c b k 0 = 1 := by simp [gau]
  rw [h₀,zero_sub] at ht
  unfold gauU at ht
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul] at ht
  convert hd using 1
  unfold fourier
  have hne := Complex.ofReal_ne_zero.mpr hc.ne'
  field_simp
  linear_combination (norm := (ring_nf; simp [Complex.I_sq]; try ring)) Complex.I*ht

def damping (c k : ℝ) := k^2/(4*c)
def turn (c b k : ℝ) := k*b/(2*c)
def ray (c b k w : ℝ) := Complex.exp (↑(-w+c/k^2*w^2) - ↑(b/k*w)*Complex.I)
def shift (c k w : ℝ) := k-2*c/k*w
def rayFn (c b k w : ℝ) := (k:ℂ) * ray c b k w * fourier c b (shift c k w)

lemma ray_diff (c b k w : ℝ) : HasDerivAt (ray c b k)
    (ray c b k w * (↑(-1+2*(c/k^2)*w:ℝ) - ↑(b/k)*Complex.I)) w := by
  have h₁ := (hasDerivAt_id' w).neg.add (((hasDerivAt_id' w).pow 2).const_mul (c/k^2))
  have h₂ := ((hasDerivAt_id' w).const_mul (b/k)).ofReal_comp.mul_const Complex.I
  convert (h₁.ofReal_comp.sub h₂).cexp using 1 <;> try rfl
  unfold ray
  simp
  ring

lemma rayFn_diff {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (b w : ℝ) :
    HasDerivAt (rayFn c b k) (-Complex.I * ray c b k w) w := by
  have h₁ : HasDerivAt (shift c k) (-(2*c/k)) w := by
    convert ((hasDerivAt_id' w).const_mul (2*c/k)).const_sub k using 1 <;> try rfl
    ring
  have h₂ := (fourier_ode hc b _).scomp w h₁
  convert ((ray_diff c b k w).const_mul (k:ℂ)).mul h₂ using 1 <;> try rfl
  simp only [Function.comp_apply,Complex.real_smul]
  have hC := Complex.ofReal_ne_zero.mpr hc.ne'
  have hK := Complex.ofReal_ne_zero.mpr hk.ne'
  unfold shift
  push_cast
  field_simp
  ring

theorem ray_formula {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (b : ℝ) :
    (k:ℂ)*fourier c b k =
      (k:ℂ)*Complex.exp (↑(-damping c k)-↑(turn c b k)*Complex.I)*fourier c b 0+
      Complex.I*(∫ w in (0:ℝ)..2*damping c k, ray c b k w) := by
  have hc' : Continuous (fun w => -Complex.I * ray c b k w) := by unfold ray;fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w _ => rayFn_diff hc hk b w) (hc'.intervalIntegrable 0 (2*damping c k))
  have h₁ : ray c b k (2*damping c k) =
      Complex.exp (↑(-damping c k)-↑(turn c b k)*Complex.I) := by
    have h₁ : -(2*damping c k)+c/k^2*(2*damping c k)^2 = -damping c k := by
      unfold damping;field_simp;ring
    have h₂ : b/k*(2*damping c k)=turn c b k := by unfold damping turn;field_simp;ring
    rw [ray,h₁,h₂]
  have h₂ : shift c k (2*damping c k) = 0 := by unfold shift damping;field_simp;ring
  unfold rayFn at h
  rw [intervalIntegral.integral_const_mul,h₁,h₂,show shift c k 0=k by simp [shift],
    show ray c b k 0=1 by simp [ray],mul_one] at h
  linear_combination h

def halfMass (c b : ℝ) := ∫ u in Ioi (0:ℝ), exp (-c*u^2-b*u)
def rayReal (c b k w : ℝ) := exp (-w+c/k^2*w^2)*cos (b/k*w)

lemma fourier_zero (c b : ℝ) : fourier c b 0 = ↑(halfMass c b) := by
  unfold fourier halfMass gau
  simp only [zero_mul,Complex.ofReal_zero,add_zero,←Complex.ofReal_exp]
  exact integral_ofReal

lemma ray_real (c b k w : ℝ) : (ray c b k w).re = rayReal c b k w := by
  simp only [ray,rayReal,Complex.exp_re,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,
    add_zero,sub_zero,zero_sub,cos_neg]

lemma ray_cont (c b k : ℝ) : Continuous (ray c b k) := by unfold ray;fun_prop

lemma int_ray_real {c k : ℝ} (hc : 0 < c) (b : ℝ) :
    (∫ w in (0:ℝ)..2*damping c k,ray c b k w).re =
      ∫ w in (0:ℝ)..2*damping c k,rayReal c b k w := by
  have hd : 0 ≤ 2*damping c k := by unfold damping; positivity
  rw [intervalIntegral.integral_of_le hd,intervalIntegral.integral_of_le hd]
  have hi : IntegrableOn (ray c b k) (Ioc 0 (2*damping c k)) :=
    (ray_cont _ _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simp_rw [←ray_real]
  exact (Complex.reCLM.integral_comp_comm hi).symm

theorem fourier_sine {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (b : ℝ) :
    k*(fourier c b k).im =
      (∫ w in (0:ℝ)..2*damping c k, rayReal c b k w) -
      k*exp (-damping c k)*sin (turn c b k)*halfMass c b := by
  have h := congrArg Complex.im (ray_formula hc hk b)
  rw [fourier_zero] at h
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.I_re,Complex.I_im,Complex.exp_im,Complex.sub_re,Complex.sub_im,
    zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,sub_zero,zero_sub,sin_neg] at h
  rw [int_ray_real hc] at h
  linarith

lemma fourier_cosine {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    (fourier c 0 k).re = exp (-damping c k)*halfMass c 0 := by
  have h := congrArg Complex.re (ray_formula hc hk 0)
  rw [fourier_zero] at h
  have hz : (∫ w in (0:ℝ)..2*damping c k,ray c 0 k w).im = 0 := by
    have he (w : ℝ) : ray c 0 k w = ↑(exp (-w+c/k^2*w^2)) := by simp [ray,Complex.ofReal_exp]
    simp_rw [he]
    rw [intervalIntegral.integral_of_le (by unfold damping;positivity)]
    have h₁ : (∫ w in Ioc (0:ℝ) (2*damping c k), (exp (-w+c/k^2*w^2):ℂ)) =
        ↑(∫ w in Ioc (0:ℝ) (2*damping c k), exp (-w+c/k^2*w^2)) := integral_ofReal
    rw [h₁]; rfl
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.ofReal_im,Complex.ofReal_re,
    Complex.I_re,Complex.I_im,Complex.exp_re,Complex.sub_re,Complex.sub_im,hz] at h
  simp [turn] at h
  exact mul_left_cancel₀ hk.ne' (by linarith)
#print axioms fourier_sine
#print axioms fourier_cosine
end
end BorosMoll
