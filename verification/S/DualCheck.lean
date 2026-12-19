import Dual

namespace BorosMoll.Dual
open Real Set MeasureTheory intervalIntegral
noncomputable section

def D : ℤ := 1000000000
def P : ℤ := 1000000000000

structure Cell where
  g : ℤ
  l : ℤ
  q₁ : ℕ
  q₂ : ℕ
  q₃ : ℕ
  q₄ : ℕ
  a : ℕ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℕ
  r : ℕ
  s : ℕ
  U : ℕ
  V : ℕ

def check (h : Cell) : Bool :=
  let ⟨g,l,q₁,q₂,q₃,q₄,a,b,c,d,e,r,s,U,V⟩ := h
  decide (0 < e) &&
  decide ((l*a-D*b)*D ≥ r*D^2) &&
  decide ((l*b+2*g*a-2*D*c-P*q₁)*D ≥ s*D^2-2*r*D*U) &&
  decide ((l*c+2*g*b-3*D*d-P*q₂)*D ≥ r*((U:ℤ)^2+2*D*V)-2*s*D*U) &&
  decide ((l*d+2*g*c-4*D*e-P*q₃)*D ≥ s*((U:ℤ)^2+2*D*V)-2*(r:ℤ)*U*V) &&
  decide ((l*e+2*g*d-P*q₄)*D ≥ (r:ℤ)*V^2-2*(s:ℤ)*U*V) &&
  decide ((2*g*e)*D ≥ (s:ℤ)*V^2)

def qpoly (h : Cell) (u : ℝ) := poly 0 (h.q₁/D) (h.q₂/D) (h.q₃/D) (h.q₄/D) u
def cellSlope (h : Cell) :=
  slope (h.a/P) (h.b/P) (h.c/P) (h.d/P) (h.e/P) (h.g/D) (h.l/D)

lemma qpoly_nn (h : Cell) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ qpoly h u := by
  unfold qpoly poly D;norm_num;positivity

lemma grows {h : Cell} (hh : check h = true) {u : ℝ} (hu : 0 ≤ u) :
    qpoly h u ≤ cellSlope h u := by
  obtain ⟨g,l,q₁,q₂,q₃,q₄,a,b,c,d,e,r,s,U,V⟩ := h
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨_,h₀⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := hh
  have h₀' := (Int.cast_le (R:=ℝ)).mpr h₀
  have h₁' := (Int.cast_le (R:=ℝ)).mpr h₁
  have h₂' := (Int.cast_le (R:=ℝ)).mpr h₂
  have h₃' := (Int.cast_le (R:=ℝ)).mpr h₃
  have h₄' := (Int.cast_le (R:=ℝ)).mpr h₄
  have h₅' := (Int.cast_le (R:=ℝ)).mpr h₅
  clear h₀ h₁ h₂ h₃ h₄ h₅
  simp only [qpoly,poly,cellSlope,slope]
  have hr : 0 ≤ (r+s*u)*(D-U*u+V*u^2:ℝ)^2 := by positivity
  unfold D P at *
  push_cast at *
  linarith only [h₀',mul_le_mul_of_nonneg_right h₁' hu,mul_le_mul_of_nonneg_right h₂' (sq_nonneg u),
    mul_le_mul_of_nonneg_right h₃' (pow_nonneg hu 3),mul_le_mul_of_nonneg_right h₄' (pow_nonneg hu 4),
    mul_le_mul_of_nonneg_right h₅' (pow_nonneg hu 5), hr]

theorem cell_bound {h : Cell} (hh : check h = true) {T : ℝ} (hT : 0 ≤ T) :
    (∫ u in (0:ℝ)..T, weight (h.g/D) (h.l/D) u * qpoly h u) ≤ h.a/P := by
  have he : 0 < (h.e:ℝ)/P := by
    have hh' := hh
    unfold check at hh'
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh'
    have h₀ : 0 < h.e := hh'.1.1.1.1.1.1
    unfold P; positivity
  have h₁ : Continuous (fun u => weight (h.g/D) (h.l/D) u * qpoly h u) := by
    unfold weight qpoly poly;fun_prop
  have h₂ : Continuous (fun u => weight (h.g/D) (h.l/D) u * cellSlope h u) := by
    unfold weight cellSlope slope poly;fun_prop
  refine le_trans (integral_mono_on hT (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
    (fun u hu => mul_le_mul_of_nonneg_left (grows hh hu.1) (exp_pos _).le)) ?_
  exact integral_bound he hT (fun _ hu => (qpoly_nn h hu).trans (grows hh hu))
#print axioms cell_bound
end
end BorosMoll.Dual
