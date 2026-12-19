import RawRecurrence

namespace BorosMoll.Fast
open Finset

def val (a : List ℕ) (i : ℕ) : ℕ := a[i]?.getD 0

def checkAll (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => P k && checkAll P k

theorem of_check {n : ℕ} {P : ℕ → Bool} (c : checkAll P n = true) :
    ∀ i < n, P i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [checkAll, Bool.and_eq_true] at c
    intro i hi
    by_cases h : i = n
    · exact h.symm ▸ c.1
    · exact ih c.2 i (by omega)

def fact : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)*fact n

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]

def rawCheck (n : ℕ) (a : List ℕ) : Bool :=
  decide (val a (n+1) = 0) &&
  decide (val a n * fact n * fact n = 2^n * fact (2*n)) &&
  checkAll (fun i => decide ((n-i)*(n+i+1)*val a i + (i+1)*(i+2)*val a (i+2) =
    (2*n+1)*(i+1)*val a (i+1))) n

theorem raw_top (n : ℕ) :
    raw n n * fact n * fact n = (2:ℤ)^n * fact (2*n) := by
  have e := Nat.choose_mul_factorial_mul_factorial (show n ≤ n+n by omega)
  rw [Nat.add_sub_cancel_left] at e
  rw [raw, Icc_self, sum_singleton, Nat.sub_self, Nat.sub_self, Nat.choose_self,
    Nat.choose_self, Nat.cast_one, mul_one, mul_one, two_mul, fact_eq, fact_eq]
  rw [mul_assoc, mul_assoc, ← mul_assoc (Nat.cast _ : ℤ)]
  simpa only [Nat.cast_mul] using congrArg (fun m : ℕ => (2:ℤ)^n * m) e

theorem raw_ok {n : ℕ} {a : List ℕ} (c : rawCheck n a = true) :
    ∀ i ≤ n+1, (val a i : ℤ) = raw n i := by
  simp only [rawCheck, Bool.and_eq_true, decide_eq_true_eq] at c
  have htop : (val a n : ℤ) = raw n n := by
    have e : (fact n : ℤ) ≠ 0 := by rw [fact_eq]; positivity
    apply mul_right_cancel₀ e
    apply mul_right_cancel₀ e
    rw [raw_top]
    exact_mod_cast c.1.2
  have high : (val a (n+1) : ℤ) = raw n (n+1) := by
    rw [c.1.1, raw, Icc_eq_empty_of_lt (by omega), sum_empty, Nat.cast_zero]
  suffices ∀ k ≤ n, (val a (n-k) : ℤ) = raw n (n-k) ∧
      (val a (n-k+1) : ℤ) = raw n (n-k+1) by
    intro i hi
    by_cases h : i = n+1
    · rwa [h]
    · simpa [Nat.sub_sub_self (show i ≤ n by omega)] using (this (n-i) (by omega)).1
  intro k hk
  induction k with
  | zero => exact ⟨htop,high⟩
  | succ k ih =>
    have prev := ih (by omega)
    let j := n-(k+1)
    have ej : n-k = j+1 := by unfold j; omega
    rw [ej] at prev
    refine ⟨?_,prev.1⟩
    have hj : j < n := by unfold j; omega
    have e := decide_eq_true_eq.mp (of_check c.2 j hj)
    have e' := congrArg (Nat.cast : ℕ → ℤ) e
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hj.le, Nat.cast_one,
      Nat.cast_ofNat, prev.1, prev.2] at e'
    apply mul_left_cancel₀ (by have : 0 < (n:ℤ)-j := by omega
                               positivity : ((n:ℤ)-j)*(n+j+1) ≠ 0)
    rw [raw_recurrence]
    exact eq_sub_of_add_eq e'

#print axioms raw_ok
end BorosMoll.Fast
