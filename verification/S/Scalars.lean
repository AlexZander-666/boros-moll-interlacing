import Matrices

namespace BorosMoll
open Real Set
noncomputable section

def pval (z v : ℝ) := (1+z)*v/2
def qval (z v : ℝ) := (1-z)*v/2
def susc (z v : ℝ) := 1 / ((cosh (pval z v))^2 * (cosh (qval z v))^2)
def W (y z v : ℝ) := susc z v * tilt y v
def excess (z v : ℝ) := cosh (2*z*v)-1
def elim (z v : ℝ) := 2.08*z^2*v^2
def errP (n : ℕ) (r y z v : ℝ) :=
  v + shape z*v^2 + 1.007*(n:ℝ)/freq n*((shape z*v^2+2*y*v)/r)

lemma short_cosh {v : ℝ} (hv : 0 ≤ v) (hd : v ≤ 0.32) : cosh v ≤ 1+0.55*v^2 := by
  have h := exp_le_exp.mpr (neg_le_neg (log_cosh_bounds hv).2)
  rw [exp_neg (log _),exp_log (cosh_pos v),←one_div] at h
  have h₁ := (le_div_iff₀ (cosh_pos v)).mp ((one_sub_le_exp_neg _).trans h)
  have h₂ : v^2 ≤ 0.32^2 := pow_le_pow_left₀ hv hd 2
  apply le_of_mul_le_mul_left _ (by nlinarith : 0 < 1-v^2/2)
  nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg v)]

lemma short_sinh {v : ℝ} (hv : 0 ≤ v) (hd : v ≤ 0.32) : sinh v ≤ 1.019*v := by
  let F (t : ℝ) := t+0.55*(t^3/3)-sinh t
  have h (t : ℝ) : HasDerivAt F (1+0.55*t^2-cosh t) t := by
    convert ( (hasDerivAt_id' t).add ((((hasDerivAt_id' t).pow 3).div_const 3).const_mul 0.55)).sub
      (hasDerivAt_sinh t) using 1 <;> try rfl
    norm_num
  have hm : MonotoneOn F (Icc 0 v) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc _ _) (fun t _ => (h t).continuousAt.continuousWithinAt)
    (fun t _ => (h t).hasDerivWithinAt) (fun t ht => by
      have hh : t ∈ Icc 0 v := interior_subset ht
      linarith [short_cosh hh.1 (hh.2.trans hd)])
  have h' := hm (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv) hv
  simp [F] at h'
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hd 2) hv]

lemma excess_bound {z v : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ v)
    (hd : v ≤ 0.32) : 0 ≤ excess z v ∧ excess z v ≤ elim z v := by
  have h : 0 ≤ z*v := mul_nonneg hz hv
  have h₂ := short_sinh h ((mul_le_of_le_one_left hv hz').trans hd)
  unfold excess elim
  rw [mul_assoc,cosh_two_mul]
  constructor
  · nlinarith [one_le_cosh (z*v)]
  · nlinarith [cosh_sq_sub_sinh_sq (z*v),pow_le_pow_left₀ (sinh_nonneg_iff.mpr h) h₂ 2,
      sq_nonneg (z*v)]

lemma susc_bounds {z v : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ v) :
    0 < susc z v ∧ susc z v ≤ 1 ∧ 1 - susc z v ≤ shape z * v^2 := by
  let a := pval z v
  let b := qval z v
  have ha : 0 ≤ a := by unfold a pval; positivity
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (sub_nonneg.mpr hz') hv) (by norm_num)
  have hc : 1 ≤ cosh a ^ 2 * cosh b ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_cosh a)) (one_le_pow₀ (one_le_cosh b))
  have hp : 0 < cosh a ^ 2 * cosh b ^ 2 := zero_lt_one.trans_le hc
  refine ⟨one_div_pos.mpr hp, (div_le_one hp).mpr hc,?_⟩
  have hh : 1-shape z*v^2 ≤ susc z v := by
    apply (one_sub_le_exp_neg _).trans
    change exp _ ≤ 1 / (cosh a ^ 2 * cosh b ^ 2)
    rw [exp_neg,←one_div]
    apply one_div_le_one_div_of_le hp
    rw [← log_le_log_iff hp (exp_pos _),log_exp,
      log_mul (pow_ne_zero _ (cosh_pos _).ne') (pow_ne_zero _ (cosh_pos _).ne'),log_pow,log_pow]
    have he : a^2+b^2=shape z*v^2 := by unfold a b pval qval shape;ring
    push_cast
    linarith [(log_cosh_bounds ha).2,(log_cosh_bounds hb).2]
  linarith

lemma tilt_form {x y : ℝ} (hxy : x = 1-2*y) (v : ℝ) :
    tilt y v = exp (-v)*den x v ∧
    exp (-v)*num x v = 1-y-y*exp (-2*v) := by
  have h : exp (-v)*exp v=1 := by rw [←exp_add,neg_add_cancel,exp_zero]
  have h₂ : exp (-2*v) = exp (-v)^2 := by rw [sq,←exp_add];ring_nf
  unfold tilt den num
  rw [hxy,cosh_eq,sinh_eq,h₂]
  constructor
  · linear_combination (y-1)*h
  · linear_combination (1-y)*h

lemma wh_form {x r y z v : ℝ} (hx : |x| ≤ 1) (hxy : x = 1-2*y) (hr : 0 < r) :
    W y z v * (radius x r v / r) = susc z v * exp (-v) ∧
    W y z v * axis x v - x =
      (susc z v - 1)*x + susc z v*y*(1-exp (-2*v)) := by
  have hp : 0 < den x v := den_pos hx
  unfold W
  rw [(tilt_form hxy v).1]
  constructor
  · unfold radius
    field_simp
  · unfold axis
    rw [show susc z v * (exp (-v)*den x v) * (num x v / den x v) =
        susc z v * (exp (-v)*num x v) by field_simp,(tilt_form hxy v).2,hxy]
    ring

lemma weight_moves {x r y z v : ℝ} (hx : |x| ≤ 1) (hxy : x = 1-2*y) (hr : 0 < r)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ v) :
    |W y z v * (radius x r v / r)| ≤ 1 ∧
    |W y z v * (radius x r v / r)-1| ≤ v + shape z*v^2 ∧
    |W y z v * axis x v - x| ≤ shape z*v^2 + 2*y*v := by
  obtain ⟨hd,hu,hl⟩ := susc_bounds hz hz' hv
  obtain ⟨hw,he⟩ := wh_form (v:=v) (z:=z) hx hxy hr
  have ht : susc z v * exp (-v) ≤ 1 :=
    mul_le_one₀ hu (exp_pos _).le (exp_le_one_iff.mpr (by linarith))
  rw [hw,he,abs_of_pos (by positivity),abs_of_nonpos (by linarith : susc z v*exp (-v)-1 ≤ 0)]
  refine ⟨ht,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (one_sub_le_exp_neg v) hd.le]
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr hu)]
    apply add_le_add ((mul_le_of_le_one_right (by linarith) hx).trans (by linarith))
    have hk : 0 ≤ 1 - exp (-2*v) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    rw [abs_of_nonneg (by positivity)]
    have he' : 1-exp (-2*v) ≤ 2*v := by rw [neg_mul];linarith [one_sub_le_exp_neg (2*v)]
    have ht' := mul_le_mul (mul_le_of_le_one_left hy hu) he' hk hy
    linarith

lemma scale_ratio {n : ℕ} (hn : 513 ≤ n) :
    (n+3:ℝ)/freq n ≤ 1.007*(n:ℝ)/freq n ∧ 1 ≤ 1.007*(n:ℝ)/freq n := by
  have hk : 513 ≤ (n:ℝ) := by exact_mod_cast hn
  have hf := freq_pos (n:=n) (by omega)
  rw [div_le_div_iff_of_pos_right hf,le_div_iff₀ hf,one_mul]
  constructor <;> nlinarith [freq_sq n]

lemma next_P {x r y z v : ℝ} {n : ℕ} (hn : 513 ≤ n)
    (hx : |x| ≤ 1) (hxy : x = 1-2*y) (hr : 0 < r)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hz' : z ≤ 1) (hv : 0 ≤ v) :
    |W y z v * (radius x r v/r)-1| +
      |((n+3:ℝ)/freq n)*((W y z v*axis x v-x)/r)| ≤ errP n r y z v := by
  obtain ⟨_,h₁,h₂⟩ := weight_moves hx hxy hr hy hz hz' hv
  have hf := freq_pos (n:=n) (by omega)
  rw [abs_mul,abs_of_pos (by positivity : 0 < (n+3:ℝ)/freq n),abs_div,abs_of_pos hr]
  exact add_le_add h₁ (mul_le_mul (scale_ratio hn).1 (div_le_div_of_nonneg_right h₂ hr.le)
    (by positivity) (by positivity))

lemma slope_P {x r y z v : ℝ} {n : ℕ} (hn : 513 ≤ n)
    (hx : 0 ≤ x) (hxy : x = 1-2*y) (hu : x^2+r^2=1) (hr : 0 < r)
    (hy : 0 ≤ y) (hv : 0 ≤ v) :
    (stretch x v-1)^2 + ((n:ℝ)/freq n * radius x r v * sinh v)^2 ≤ (errP n r y z v)^2 := by
  have hh : x ≤ 1 := by linarith
  have hp : 0 < den x v := den_pos (abs_le.mpr ⟨by linarith,hh⟩)
  have hs : 0 ≤ shape z := by unfold shape;positivity
  have hf := freq_pos (n:=n) (by omega)
  obtain ⟨hl,hg⟩ := stretch_exp hx hh hv
  have h₁ : (stretch x v-1)^2 ≤ v^2 := by
    rw [←neg_sq (stretch x v-1)]
    apply pow_le_pow_left₀ _ _ 2
    · linarith [exp_le_one_iff.mpr (by nlinarith : -(x*v) ≤ 0)]
    · linarith [one_sub_le_exp_neg v]
  have h₂ : radius x r v * sinh v ≤ r*v := by
    unfold radius
    rw [div_mul_eq_mul_div, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hr.le
    apply le_trans _ (tanh_bounds hv).2.1
    rw [tanh_eq_sinh_div_cosh]
    exact div_le_div_of_nonneg_left (sinh_nonneg_iff.mpr hv) (cosh_pos _)
      (le_add_of_nonneg_right (mul_nonneg hx (sinh_nonneg_iff.mpr hv)))
  have h₃ : ((n:ℝ)/freq n * radius x r v * sinh v)^2 ≤ (r*v)^2 := by
    have hb := sinh_nonneg_iff.mpr hv
    have hk : 0 < radius x r v := div_pos hr hp
    apply pow_le_pow_left₀ (by positivity) _ 2
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity)
      ((le_abs_self _).trans (freq_bounds (n:=n) (by omega)).1)).trans h₂
  have h₄ : v+2*y*v ≤ errP n r y z v := by
    have hq : 2*y*v ≤ (shape z*v^2+2*y*v)/r := by
      apply (le_div_iff₀ hr).mpr
      exact (mul_le_of_le_one_right (by positivity) (by nlinarith [sq_nonneg x] : r ≤ 1)).trans
        (le_add_of_nonneg_left (by positivity))
    exact add_le_add (le_add_of_nonneg_right (by positivity))
      (hq.trans (le_mul_of_one_le_left (by positivity) (scale_ratio hn).2))
  refine (add_le_add h₁ h₃).trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) h₄ 2))
  have h₅ : r^2 ≤ 4*y := by rw [hxy] at hu; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h₅ (sq_nonneg v),sq_nonneg (y*v)]
#print axioms slope_P
#print axioms next_P
#print axioms excess_bound
end
end BorosMoll
