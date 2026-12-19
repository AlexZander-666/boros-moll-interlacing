import Flow

namespace BorosMoll
open Real Set
noncomputable section

def freq (n : ℕ) := √((n:ℝ)*(n+3))

lemma freq_sq (n : ℕ) : freq n ^ 2 = (n:ℝ)*(n+3) :=
  Real.sq_sqrt (by positivity)

lemma freq_pos {n : ℕ} (hn : 0 < n) : 0 < freq n := by
  unfold freq
  positivity

structure Jet where
  val : ℝ
  fst : ℝ
  snd : ℝ

def jac (x : ℝ) : ℕ → Jet
  | 0 => ⟨1,0,0⟩
  | n+1 =>
    let j := jac x n
    ⟨x * j.val - (1 - x^2) * j.fst / (n+3:ℝ),
      (n+1:ℝ) * (j.val + x * j.fst / (n+3:ℝ)),
      (n+1:ℝ) * (((n+4:ℝ) * j.fst + x * j.snd) / (n+3:ℝ))⟩

def C (n : ℕ) (x : ℝ) := (jac x n).val
def D (n : ℕ) (x : ℝ) := (jac x n).fst
def D₂ (n : ℕ) (x : ℝ) := (jac x n).snd
def L (n : ℕ) (x : ℝ) :=
  C n x + (1-x^2) / 2 * (n * C n x - x * D n x)
def L₁ (n : ℕ) (x : ℝ) :=
  (n+1:ℝ) / 2 * (n*x*C n x + (1-x^2)*D n x)

lemma C_succ (n : ℕ) (x : ℝ) :
    C (n+1) x = x*C n x - (1-x^2)*D n x / (n+3:ℝ) := rfl
lemma D_succ (n : ℕ) (x : ℝ) :
    D (n+1) x = (n+1:ℝ)*(C n x+x*D n x/(n+3:ℝ)) := rfl
lemma D₂_succ (n : ℕ) (x : ℝ) :
    D₂ (n+1) x = (n+1:ℝ)*(((n+4:ℝ)*D n x+x*D₂ n x)/(n+3:ℝ)) := rfl

lemma L_succ (n : ℕ) (x : ℝ) :
    L (n+1) x = x*L n x - (1-x^2)*L₁ n x/(n+1:ℝ) := by
  unfold L L₁
  rw [C_succ,D_succ]
  push_cast
  field_simp
  ring

theorem jac_ode (n : ℕ) : JacobiODE (C n) (D n) (D₂ n) (freq n) := by
  induction n with
  | zero =>
    refine ⟨fun t => hasDerivAt_const t 1,fun t => hasDerivAt_const t 0,?_⟩
    intro t
    simp [freq_sq,D,D₂,jac]
  | succ n ih =>
    constructor
    · intro t
      have ho := ih.ode t
      rw [freq_sq] at ho
      have ha := (hasDerivAt_id' t).mul (ih.dC t)
      have hb := (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id' t).pow 2)).mul
        (ih.dD t)).div_const (n+3:ℝ)
      convert ha.sub hb using 1 <;> try rfl
      rw [D_succ]
      simp
      field_simp
      linear_combination ho
    · intro t
      have ha := ((hasDerivAt_id' t).mul (ih.dD t)).div_const (n+3:ℝ)
      convert ((ih.dC t).add ha).const_mul (n+1:ℝ) using 1 <;> try rfl
      rw [D₂_succ]
      field_simp
      ring
    · intro t
      have ho := ih.ode t
      rw [freq_sq] at ho
      rw [C_succ,D_succ,D₂_succ,freq_sq]
      push_cast
      field_simp
      linear_combination (n+1:ℝ)*t * ho

lemma L_deriv (n : ℕ) (t : ℝ) : HasDerivAt (L n) (L₁ n t) t := by
  have h := jac_ode n
  have ho := h.ode t
  rw [freq_sq] at ho
  have ha := ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id' t).pow 2)).div_const 2
  have hb := ((h.dC t).const_mul (n:ℝ)).sub ((hasDerivAt_id' t).mul (h.dD t))
  convert (h.dC t).add (ha.mul hb) using 1 <;> try rfl
  unfold L₁
  simp
  linear_combination (t/2) * ho

lemma jac_nonzero (n : ℕ) (x : ℝ) : ¬ (C n x = 0 ∧ D n x = 0) := by
  induction n with
  | zero => simp [C,jac]
  | succ n ih =>
    rintro ⟨hc,hd⟩
    rw [D_succ] at hd
    rw [C_succ] at hc
    have p : 0 < (n+1:ℝ) := by positivity
    have hd' := (mul_eq_zero.mp hd).resolve_left p.ne'
    field_simp at hc hd'
    apply ih
    constructor
    · apply (mul_eq_zero.mp (show (n+3:ℝ)*C n x = 0 by
        linear_combination x*hc + (1-x^2)*hd')).resolve_left (by positivity)
    · linear_combination -hc + x*hd'

lemma jac_norm_pos {x r : ℝ} {n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    0 < ‖jacVec (C n) (D n) x r (freq n) 0‖ := by
  rw [norm_pos_iff]
  intro he
  have hc := congrArg Complex.re he
  have hd := congrArg Complex.im he
  simp [jacVec,axis,radius,num,den] at hc hd
  exact jac_nonzero n x ⟨hc,by simpa [hr.ne',(freq_pos hn).ne'] using hd⟩

lemma scaled_ode (n : ℕ) (s : ℝ) :
    JacobiODE (fun t => C n t/s) (fun t => D n t/s) (fun t => D₂ n t/s) (freq n) := by
  have h := jac_ode n
  refine ⟨fun t => (h.dC t).div_const _,fun t => (h.dD t).div_const _,?_⟩
  intro t
  simp only [←mul_div_assoc,←sub_div,←add_div,h.ode,zero_div]

def Yn (n : ℕ) (x r v : ℝ) :=
  jacVec (C n) (D n) x r (freq n) v / ↑‖jacVec (C n) (D n) x r (freq n) 0‖

lemma Y_init {x r : ℝ} {n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    ‖Yn n x r 0‖ = 1 := by
  rw [Yn,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (jac_norm_pos hr hn).ne'

theorem normalized_flow {x r v : ℝ} {n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (hu : x^2+r^2 = 1) (hv : 0 ≤ v) :
    let M := osc (freq n*r) (travel x v) (Yn n x r 0)
    ‖Yn n x r v‖ ≤ exp (3*v) ∧
    ‖Yn n x r v - M‖ ≤ 3*v * exp (3*v) ∧
    ‖Yn n x r v - (exp (-1.5 * log (stretch x v)):ℂ) * M‖ ≤ 1.5*v * exp (3*v) := by
  let s := ‖jacVec (C n) (D n) x r (freq n) 0‖
  have hy : jacVec (fun t => C n t/s) (fun t => D n t/s) x r (freq n) = Yn n x r := by
    ext1 t
    simp only [Yn,jacVec,Complex.ofReal_div,Complex.ofReal_mul]
    unfold s jacVec
    push_cast
    ring
  have h₀ := Y_init (x:=x) hr hn
  rw [←hy] at h₀
  simpa only [hy] using jac_flow hu (freq_pos hn) (scaled_ode n s) h₀ hv

#print axioms normalized_flow
#print axioms L_deriv
#print axioms L_succ
end
end BorosMoll
