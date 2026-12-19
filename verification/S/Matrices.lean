import Bernstein

namespace BorosMoll
open Real Set
noncomputable section

def v2 (a b : ℝ) : ℂ := ⟨a,b⟩

lemma v2_norm (a b : ℝ) : ‖v2 a b‖ ^ 2 = a^2+b^2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply,v2,sq]

lemma v2_shrink {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (Y : ℂ) :
    ‖v2 (a*Y.re) (b*Y.im)‖ ≤ ‖Y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [v2_norm,Complex.sq_norm,Complex.normSq_apply,←sq,←sq,mul_pow,mul_pow]
  exact add_le_add
    (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_le.mp ha]))
    (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_le.mp hb]))

lemma v2_ortho {r x : ℝ} (hu : x^2+r^2=1) (Y : ℂ) :
    ‖v2 (r*Y.re+x*Y.im) (-x*Y.re+r*Y.im)‖ = ‖Y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [v2_norm,Complex.sq_norm,Complex.normSq_apply]
  linear_combination (Y.re^2+Y.im^2)*hu

def spin (n : ℕ) (x r : ℝ) (Y : ℂ) :=
  v2 (r*((n:ℝ)/freq n*Y.re)+x*Y.im) (-x*((n:ℝ)/freq n*Y.re)+r*Y.im)

def matB (n : ℕ) (x r : ℝ) (Y : ℂ) := v2 0 Y.im - (freq n*r/2) •
  v2 (spin n x r Y).re (((n+1:ℝ)/freq n)*(spin n x r Y).im)

lemma freq_bounds {n : ℕ} (hn : 0 < n) :
    |(n:ℝ)/freq n| ≤ 1 ∧ |(n+1:ℝ)/freq n| ≤ 1 := by
  have hp := freq_pos hn
  have hk : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    div_le_iff₀ hp,div_le_iff₀ hp,one_mul]
  constructor <;> nlinarith [freq_sq n]

lemma spin_norm {n : ℕ} {r x : ℝ} (hn : 0 < n) (hu : x^2+r^2=1) (Y : ℂ) :
    ‖spin n x r Y‖ ≤ ‖Y‖ := by
  let Z := v2 ((n:ℝ)/freq n*Y.re) (1*Y.im)
  have h := (v2_ortho hu Z).le.trans (v2_shrink (freq_bounds hn).1 (by norm_num) Y)
  simpa only [spin,Z,v2,one_mul] using h

lemma matB_norm {n : ℕ} {r x : ℝ} (hn : 0 < n) (hu : x^2+r^2=1) (hr : 0 ≤ r) (Y : ℂ) :
    ‖matB n x r Y‖ ≤ (1+freq n*r/2) * ‖Y‖ := by
  have h₁ : ‖v2 0 Y.im‖ ≤ ‖Y‖ := by
    simpa only [zero_mul,one_mul] using
      v2_shrink (by norm_num : |(0:ℝ)| ≤ 1) (by norm_num : |(1:ℝ)| ≤ 1) Y
  have h₂ := (v2_shrink (by norm_num : |(1:ℝ)| ≤ 1)
    (freq_bounds hn).2 (spin n x r Y)).trans (spin_norm hn hu Y)
  simp only [one_mul] at h₂
  have hf := freq_pos hn
  unfold matB
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (by positivity),add_mul,one_mul]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))

def rawY (n : ℕ) (x r : ℝ) := v2 (C n x) (-r * D n x / freq n)
def S (n : ℕ) (x E : ℝ) := (1+E)*C n x - E*L n x
def S₁ (n : ℕ) (x E : ℝ) := (1+E)*D n x - E*L₁ n x
def rawJ (n : ℕ) (x r E : ℝ) := v2 (S n x E) (-r * S₁ n x E / freq n)
def legCorrection (n : ℕ) (x r : ℝ) := -2*r*L₁ n x/((n+1:ℝ)*freq n)

lemma J_matrix {n : ℕ} {r x : ℝ} (hn : 0 < n) (hu : x^2+r^2=1) (E : ℝ) :
    rawJ n x r E = rawY n x r + E • matB n x r (rawY n x r) := by
  have hp := freq_pos hn
  apply Complex.ext <;> simp [rawJ,rawY,S,S₁,L,L₁,v2,matB,spin,show 1-x^2=r^2 by linarith]
    <;> field_simp <;> ring

lemma leg_spin {n : ℕ} {r x : ℝ} (hn : 0 < n) (hu : x^2+r^2=1) :
    legCorrection n x r = r * (spin n x r (rawY n x r)).im := by
  have hp := freq_pos hn
  simp [legCorrection,spin,rawY,v2,L₁,show 1-x^2=r^2 by linarith]
  field_simp
  ring

lemma leg_bound {n : ℕ} {r x : ℝ} (hn : 0 < n) (hu : x^2+r^2=1) :
    |legCorrection n x r| ≤ ‖rawY n x r‖ := by
  rw [leg_spin hn hu,abs_mul]
  have hr : |r| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans
    ((Complex.abs_im_le_norm _).trans (spin_norm hn hu _))

lemma J_bound {n : ℕ} {r x E : ℝ} (hn : 0 < n) (hu : x^2+r^2=1)
    (hr : 0 ≤ r) (he : 0 ≤ E) :
    ‖rawJ n x r E - rawY n x r‖ ≤ E*(1+freq n*r/2)*‖rawY n x r‖ := by
  rw [J_matrix hn hu,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (matB_norm hn hu hr _) he

def rawNext (n : ℕ) (x r X E W : ℝ) :=
  v2 (S n X E) (((n+3:ℝ)/(freq n*r))*(W*S (n+1) X E - x*S n X E))
def rawSlope (n : ℕ) (X R E h v : ℝ) :=
  v2 (S n X E) (h*(rawJ n X R E).im - (n:ℝ)/freq n*R*sinh v*S n X E)

lemma next_identity {n : ℕ} {r X R : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hu : X^2+R^2=1) (x E W : ℝ) :
    (rawNext n x r X E W).im =
      W*(R/r)*(rawJ n X R E).im + ((n+3:ℝ)/freq n)*((W*X-x)/r)*S n X E -
        W*(R/r)*E*legCorrection n X R := by
  have hf := freq_pos hn
  simp only [rawNext,v2,rawJ,S,S₁,legCorrection,C_succ,L_succ,show 1-X^2=R^2 by linarith]
  field_simp
  ring

lemma v2_dist {Z U : ℂ} (h : Z.re = U.re) : ‖Z-U‖ = |Z.im-U.im| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,h,sub_self,sq_abs]
  ring

lemma slope_bound {n : ℕ} {X R E h v p : ℝ}
    (hp : 0 ≤ p) (he : (h-1)^2 + ((n:ℝ)/freq n*R*sinh v)^2 ≤ p^2) :
    ‖rawSlope n X R E h v - rawJ n X R E‖ ≤ p * ‖rawJ n X R E‖ := by
  rw [v2_dist (by rfl)]
  let J := rawJ n X R E
  let b := (n:ℝ)/freq n*R*sinh v
  change |h*J.im - b*J.re - J.im| ≤ p*‖J‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (sq_nonneg ‖J‖))
  rw [Complex.sq_norm,Complex.normSq_apply]
  change _ ≤ ((h-1)^2 + b^2) * _
  nlinarith only [sq_nonneg ((h-1)*J.re + b*J.im)]

lemma next_bound {n : ℕ} {x r X R E W p : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hu : X^2+R^2=1) (he : 0 ≤ E) (hw : |W*(R/r)| ≤ 1)
    (hp : |W*(R/r)-1| + |((n+3:ℝ)/freq n)*((W*X-x)/r)| ≤ p) :
    ‖rawNext n x r X E W - rawJ n X R E‖ ≤
      p * ‖rawJ n X R E‖ + E*‖rawY n X R‖ := by
  rw [v2_dist (by rfl),next_identity hn hr hu]
  let J := rawJ n X R E
  let b := ((n+3:ℝ)/freq n)*((W*X-x)/r)
  let a := W*(R/r)
  have er : |a*E * legCorrection n X R| ≤ E*‖rawY n X R‖ := by
    rw [abs_mul,abs_mul,abs_of_nonneg he]
    exact mul_le_mul (mul_le_of_le_one_left he hw) (leg_bound hn hu) (abs_nonneg _) he
  have hh : |(a-1) * J.im + b * J.re| ≤ p * ‖J‖ := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _))
  change |a*J.im + b*J.re - a*E*legCorrection n X R - J.im| ≤ _
  rw [show a*J.im + b*J.re - a*E*legCorrection n X R - J.im =
      (a-1)*J.im+b*J.re - a*E*legCorrection n X R by ring]
  exact (abs_sub _ _).trans (add_le_add hh er)

#print axioms next_bound
#print axioms slope_bound
#print axioms J_bound
end
end BorosMoll
