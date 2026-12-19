import Slide
namespace BorosMoll.Fast

def lessHead (_ : ℕ) (a b : List ℕ) : Bool := decide (val a 0 < val b 0)

def crossSlide (r s : Data) : Bool :=
  slide lessHead r.n 0 s.hi r.lo && slide lessHead r.n 0 r.hi s.lo.tail

theorem crossSlide_ok {r s : Data} (h : crossSlide r s = true) : crossed r s = true := by
  rw [crossSlide, Bool.and_eq_true] at h
  apply all_of_check
  intro i hi
  apply decide_eq_true
  have a := slide_sound h.1 i hi
  have b := slide_sound h.2 i hi
  simp only [lessHead, at_drop, add_zero, decide_eq_true_eq] at a b
  refine ⟨a,?_⟩
  rw [show val s.lo.tail i = val s.lo (i+1) by cases s.lo <;> simp [val]] at b
  exact b

#print axioms crossSlide_ok
end BorosMoll.Fast
