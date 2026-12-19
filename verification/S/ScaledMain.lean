import DualCheck

namespace BorosMoll.Dual
open Real Set MeasureTheory intervalIntegral
noncomputable section

def errors (n : ℕ) (x r y z v : ℝ) :=
  boundOne n r y z v + 2*allowance x (n*shape z) (2*n*y) v +
  correction x (n*shape z) (2*n*y) (shape z) v

lemma errors_cont (n : ℕ) (x r y z : ℝ) : Continuous (errors n x r y z) := by
  unfold errors allowance correction cost BorosMoll.phaseWeight phaseDelta
  exact ((boundOne_cont n r y z).add (by fun_prop)).add (by fun_prop)

lemma scaled_eq {t : ℝ} (ht : 0 < t) (n : ℕ) (x r y z ℓ : ℝ) :
    ℓ/t*mainError n x r y z =
    ∫ u in (0:ℝ)..0.32/t, ℓ*errors n x r y z (t*u) := by
  have h₁ : Continuous (allowance x (n*shape z) (2*n*y)) := by
    unfold allowance cost phaseDelta;fun_prop
  have h₂ : Continuous (correction x (n*shape z) (2*n*y) (shape z)) := by
    unfold correction BorosMoll.phaseWeight;fun_prop
  have h₃ : Continuous (fun v => 2*allowance x (n*shape z) (2*n*y) v) := continuous_const.mul h₁
  have h₄ : Continuous (fun v => boundOne n r y z v + 2*allowance x (n*shape z) (2*n*y) v) :=
    (boundOne_cont n r y z).add h₃
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ ht.ne',
    mul_zero,mul_div_cancel₀ _ ht.ne',smul_eq_mul,←mul_assoc,←div_eq_mul_inv]
  unfold errors mainError
  rw [intervalIntegral.integral_add (h₄.intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _),intervalIntegral.integral_add ((boundOne_cont n r y z).intervalIntegrable _ _)
    (h₃.intervalIntegrable _ _),intervalIntegral.integral_const_mul]

def q₁ (s m b y : ℝ) := (3.5+3*y)*s+1.007*m*b
def q₂ (t s p m b A c y w : ℝ) :=
  2*s*A*t+1.007*m*c+2.08*w*(2*s*t+p/2)+s*2*((1-0.405*(1-2*y))*b+5*t/4)
def q₃ (t s p m b w : ℝ) :=
  2.08*w*t*(s*t+p/2+1.007*b*(m*t+s/2))
def q₄ (t s p m A c w : ℝ) :=
  2.08*w*t*(A*t*(s*t+p/2)+1.007*c*(m*t+s/2))+s*c*t/3

def combined (t s p m b A c y w u : ℝ) :=
  poly 0 (q₁ s m b y) (q₂ t s p m b A c y w) (q₃ t s p m b w) (q₄ t s p m A c w) u

def rawPoly (n : ℕ) (x r y z v : ℝ) :=
  errVec n r y z v + 2 *cost x (n*shape z) (2*n*y) v + ((2.5-1.5*x)*v+shape z*v^2)

set_option maxHeartbeats 1200000 in
lemma combine_exact {n : ℕ} {x r y t a b k : ℝ} (h : WaveParams n x r y t a b k) (z ℓ u : ℝ) :
    ℓ*rawPoly n x r y z (t*u) =
      combined t (ℓ*t) (ℓ*k*t) (ℓ*t/k) b (shape z) (a*shape z) y (z^2) u := by
  have ht := h.ht
  have hf := freq_pos h.hn'
  have hr := h.hr
  rw [h.hxy,h.hk,h.hb,h.ha]
  unfold rawPoly errVec errP boundJ elim cost combined poly q₁ q₂ q₃ q₄
  field_simp
  ring

#print axioms combine_exact
end
end BorosMoll.Dual
