import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.SuccPred
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BorosMoll
open Finset
noncomputable section

/-- Coefficients from the question. The empty sum gives zero for i > n. -/
def coeff (n i : ℕ) : ℝ :=
  (∑ k ∈ Icc i n, (2 : ℝ)^k * Nat.choose (2*n-2*k) (n-k) *
    Nat.choose (n+k) k * Nat.choose k i) / 4^n

def turan (n i : ℕ) : ℝ :=
  coeff n i ^ 2 - (if i = 0 then 0 else coeff n (i-1)) * coeff n (i+1)

def row (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range (n+1), turan n i * x ^ i

def Rows (n : ℕ) (a : Fin n → ℝ) : Prop :=
  StrictMono a ∧ (∀ i, a i < 0) ∧ ∀ x, row n x = 0 ↔ ∃ i, a i = x

def Pair (n : ℕ) : Prop :=
  ∃ (a : Fin n → ℝ) (b : Fin (n+1) → ℝ), Rows n a ∧ Rows (n+1) b ∧
    ∀ i : Fin n, b i.castSucc < a i ∧ a i < b i.succ

def Problem : Prop := ∀ n : ℕ, 1 ≤ n → Pair n

theorem assemble (small : ∀ n, 1 ≤ n → n ≤ 512 → Pair n)
    (step : ∀ n, 513 ≤ n → (∃ a, Rows n a) → Pair n) : Problem := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k+1 ≤ 512
    · exact small _ hn hk
    · obtain ⟨_, b, _, hb, _⟩ := ih (by omega)
      exact step _ (by omega) ⟨b,hb⟩

/-- Strict distances to a common planar target force the two vertical vectors
    to have the same sign at an actual old root. -/
theorem vertical {x y a b : ℝ}
    (ha : x^2 + (a-y)^2 < x^2 + y^2)
    (hb : x^2 + (b-y)^2 < x^2 + y^2) : 0 < a*b := by
  have pa : 0 < a*y := by nlinarith [sq_nonneg a]
  have pb : 0 < b*y := by nlinarith [sq_nonneg b]
  apply pos_of_mul_pos_right _ (sq_nonneg y)
  calc
    0 < (a*y)*(b*y) := mul_pos pa pb
    _ = y^2*(a*b) := by ring

theorem common_target {x y deriv new scale₁ scale₂ : ℝ}
    (hs : 0 < scale₁) (ht : 0 < scale₂)
    (hd : x^2 + (scale₁ * deriv - y)^2 < x^2 + y^2)
    (hn : x^2 + (scale₂ * new - y)^2 < x^2 + y^2) :
    0 < deriv * new := by
  apply pos_of_mul_pos_right _ (mul_pos hs ht).le
  calc
    0 < (scale₁ * deriv) * (scale₂ * new) := vertical hd hn
    _ = (scale₁*scale₂) * (deriv * new) := by ring

#print axioms assemble
#print axioms vertical
#print axioms common_target
end
end BorosMoll
