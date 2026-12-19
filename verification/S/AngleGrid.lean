import ArcBase

namespace BorosMoll.Dual
open Real Set MeasureTheory intervalIntegral
noncomputable section

def CoversArc (i : ℕ) (z : Arc) : Prop :=
  ∀ θ ∈ Icc (knot i) (knot (i+1)), val z.lo ≤ sin θ ^ 2 ∧ sin θ ^ 2 ≤ val z.hi

theorem covers_cosine {i : ℕ} {z : Arc} {p q : ℤ} {a b : ℕ}
    (hl : Near i p a) (hu : Near (i+1) q b)
    (hh : i < 40 ∧ D*(p+a) ≤ E*(D-2*(z.lo:ℤ)) ∧ E*(D-2*(z.hi:ℤ)) ≤ D*(q-b)) :
    CoversArc i z := by
  have hi : (i:ℝ)+1 ≤ 40 := by exact_mod_cast hh.1
  have h₁ := (Int.cast_le (R:=ℝ)).mpr hh.2.1
  have h₂ := (Int.cast_le (R:=ℝ)).mpr hh.2.2
  have h₃ : 2*knot (i+1) ≤ π := by
    unfold knot;push_cast;linarith [mul_le_mul_of_nonneg_right hi Real.pi_pos.le]
  have h₀ : 0 ≤ 2*knot i := by unfold knot;positivity
  intro θ hθ
  have h₄ := Real.cos_le_cos_of_nonneg_of_le_pi h₀ (by linarith [hθ.2] : 2*θ ≤ π)
    (by linarith [hθ.1])
  have h₅ := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.1] : 0 ≤ 2*θ) h₃
    (by linarith [hθ.2])
  rw [Real.cos_two_mul_eq_one_sub θ] at h₄ h₅
  rw [Near,abs_le] at hl hu
  unfold val D E at *
  push_cast at *
  constructor <;> linarith only [h₁,h₂,h₄,h₅,hl.2,hu.1]

lemma nearForty : Near 40 (-E) 0 := by
  rw [Near,show 2*knot 40=π by unfold knot;push_cast;ring,Real.cos_pi]
  simp

inductive GoodGrid : ℕ → List Arc → Prop
  | finish : GoodGrid 40 []
  | next {i : ℕ} {z : Arc} {zs : List Arc} : CoversArc i z → GoodGrid (i+1) zs → GoodGrid i (z::zs)

def matchesGrid (e : Band) : List Arc → List Cell → Bool
| [], [] => true
| z::zs,C::cs => arcCheck e z C && matchesGrid e zs cs
| _,_ => false

def total : List Cell → ℕ
| [] => 0
| C::cs => C.a + total cs

lemma grid_int {i : ℕ} {zs : List Arc} (hg : GoodGrid i zs)
    {n : ℕ} {x r y t a b k : ℝ} (h : WaveParams n x r y t a b k)
    {e : Band} (he : Covers e a b t k y) {cs : List Cell} (hc : matchesGrid e zs cs = true) :
    max 1 k/t*(∫ θ in knot i..π/2,mainError n x r y (sin θ)) ≤ π/80*(total cs/P) := by
  induction hg generalizing cs with
  | finish =>
    cases cs with
    | nil => simp [show knot 40=π/2 by unfold knot;push_cast;ring,total]
    | cons => simp [matchesGrid] at hc
  | @next i z zs hz _ ih =>
    cases cs with
    | nil => simp [matchesGrid] at hc
    | cons C cs =>
      rw [matchesGrid,Bool.and_eq_true] at hc
      have hh := ih hc.2
      have hl : Continuous (fun θ => mainError n x r y (sin θ)) :=
        (mainError_cont n x r y).comp continuous_sin
      have ht : (∫ θ in knot i..knot (i+1),max 1 k/t*mainError n x r y (sin θ)) ≤
          ∫ _θ in knot i..knot (i+1), (C.a:ℝ)/P := by
        apply intervalIntegral.integral_mono_on (knot_mono _) ((continuous_const.mul hl).intervalIntegrable _ _)
          intervalIntegrable_const
        exact fun θ hθ => arcCheck_ok h he (hz θ hθ).1 (hz θ hθ).2 hc.1
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,
        show knot (i+1)-knot i=π/80 by unfold knot;push_cast;ring] at ht
      rw [←intervalIntegral.integral_add_adjacent_intervals (hl.intervalIntegrable _ (knot (i+1)))
        (hl.intervalIntegrable _ _),total,Nat.cast_add]
      rw [mul_add,add_div,mul_add]; exact add_le_add ht hh

lemma grid_mean {zs : List Arc} (hg : GoodGrid 0 zs)
    {n : ℕ} {x r y t a b k : ℝ} (h : WaveParams n x r y t a b k)
    {e : Band} (he : Covers e a b t k y) {cs : List Cell} (hc : matchesGrid e zs cs = true) :
    max 1 k/t*meanReal (mainError n x r y) ≤ (total cs:ℝ)/(40*P) := by
  have hu := grid_int hg h he hc
  rw [show knot 0=0 by simp [knot]] at hu
  have hp := mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2/π)
  rw [show (2:ℝ)/π*(π/80*(total cs/P))=total cs/(40*P) by unfold P;field_simp;ring] at hp
  rw [meanReal,mul_left_comm]
  exact hp

#print axioms covers_cosine
#print axioms grid_mean
end
end BorosMoll.Dual
