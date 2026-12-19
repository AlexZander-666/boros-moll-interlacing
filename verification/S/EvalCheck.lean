import RawCheck
namespace BorosMoll.Fast
open Finset

def deltaCheck (n : ℕ) (a c : List ℕ) : Bool :=
  decide (c.length = n+1) && checkAll (fun i =>
    decide (val c i + (if i = 0 then 0 else val a (i-1))*val a (i+1) =
      val a i * val a i)) (n+1)

theorem delta_ok {n : ℕ} {a c : List ℕ} (h : rawCheck n a = true)
    (t : deltaCheck n a c = true) (i : ℕ) (hi : i ≤ n) :
    (val c i : ℤ) = delta n i := by
  rw [deltaCheck, Bool.and_eq_true] at t
  have e := congrArg (Nat.cast : ℕ → ℤ) (decide_eq_true_eq.mp (of_check t.2 i (by omega)))
  rw [delta, sq, ← raw_ok h i (by omega), ← raw_ok h (i-1) (by omega),
    ← raw_ok h (i+1) (by omega)]
  apply eq_sub_of_add_eq
  simpa only [Nat.cast_add, Nat.cast_mul, apply_ite (Nat.cast : ℕ → ℤ), Nat.cast_zero] using e

def horner (a b : ℕ) : List ℕ → ℕ × ℕ × ℕ
| [] => (0,0,1)
| c::cs =>
  let r := horner a b cs
  (c*r.2.2 + a*r.2.1, a*r.1,b*r.2.2)

def diff (r : ℕ × ℕ × ℕ) : ℤ := (r.1:ℤ) - r.2.1

theorem power (a b : ℕ) (c : List ℕ) : (horner a b c).2.2 = b^c.length := by
  induction c with
  | nil => simp [horner]
  | cons x l ih => simp [horner, ih, pow_succ, Nat.mul_comm]

theorem horner_spec (a b : ℕ) (c : List ℕ) : diff (horner a b c) =
    ∑ i ∈ range c.length, (val c i:ℤ) * (-(a:ℤ))^i * (b:ℤ)^(c.length - 1 - i) := by
  induction c with
  | nil => simp [horner,diff]
  | cons x l ih =>
    rw [List.length_cons,sum_range_succ']
    have hv : val (x::l) 0 = x := rfl
    rw [hv, pow_zero, mul_one, Nat.add_sub_cancel, Nat.sub_zero, add_comm]
    have e : diff (horner a b (x::l)) =
        (x:ℤ)*b^l.length + -(a:ℤ)*diff (horner a b l) := by
      rw [horner, diff, diff, power]
      dsimp
      ring
    rw [e, ih, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    have hx : val (x::l) (i+1) = val l i := rfl
    rw [hx,show l.length-(i+1)=l.length-1-i by omega,pow_succ]
    ring

def signAt (c : List ℕ) (q : ℕ) : ℤ :=
  diff (horner (2^53-q) q c)

theorem signAt_ok {n : ℕ} {a c : List ℕ} (h : rawCheck n a = true)
    (t : deltaCheck n a c = true) {q : ℕ} (hq : q < 2^53) :
    signAt c q = homogeneous n ((q:ℤ)-Q) := by
  have sz : c.length = n+1 := by
    have ht := t
    rw [deltaCheck, Bool.and_eq_true] at ht
    exact decide_eq_true_eq.mp ht.1
  rw [signAt,horner_spec,sz,Nat.add_sub_cancel,homogeneous]
  apply sum_congr rfl
  intro i hi
  rw [delta_ok h t i (Nat.le_of_lt_succ (mem_range.mp hi)), Nat.cast_sub hq.le,
    sub_add_cancel, show -(↑((2:ℕ)^53)-(q:ℤ)) = (q:ℤ)-Q-Q by unfold Q; norm_num; ring]

#print axioms signAt_ok
end BorosMoll.Fast
