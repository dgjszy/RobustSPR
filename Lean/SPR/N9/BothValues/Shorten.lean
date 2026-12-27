import SPR.N9.BothValues.Factors

/-!
# Pair every early factor before taking a scalar upper bound
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


private theorem squeeze {x y z : ℝ} (hp : 0 < x) (hy : x < y) (hz : x < z) :
    x^2 < y*z := by
  rw [sq]
  exact mul_lt_mul_of_pos_of_nonneg' hy hz.le hp (hp.trans hy).le

def saving := l C C.c * l C C.ξ * r C C.j * r C C.N * l C 0

theorem paid : 0 < saving C :=
  mul_pos (mul_pos (mul_pos (mul_pos (lp C (cu C)) (lp C (ξu C)))
    (rp C (vj C))) (rp C (vN C))) (lp C C.zero_u)

def bill := l C C.ρ * l C C.π * r C C.y * (r C C.δ)^2

def part := l C C.c * l C C.ξ * r C C.j * l C 0

theorem compare_core {o : ℝ} (ho : r C C.O ≤ o) :
    T C < part C * o * (bill C * r C C.Y) := by
  have hbu := C.bs.trans C.su
  have ha := squeeze (lp C (au C)) (earlier C C.ca (au C)) (earlier C (ρa C) (au C))
  have hb := squeeze (lp C hbu) (earlier C (C.ξπ.trans C.πb) hbu) (earlier C C.πb hbu)
  have hp := squeeze (rp C (vp C)) (later C (vj C) C.jp) (later C C.vy (yp C))
  have hq := pow_lt_pow_left₀ (later C (vδ C) C.δq) (rp C (vq C)).le (by decide : 2 ≠ 0)
  have hα := earlier C (C.origin.trans C.ωα) (αu C)
  have step {a b c d : ℝ} (h : a < b) (h' : c < d) (ha : 0 < a) (hc : 0 < c) :
      a*c < b*d := mul_lt_mul_of_pos_of_nonneg' h h'.le hc (ha.trans h).le
  have hab := step ha hb (sq_pos_of_pos (lp C (au C))) (sq_pos_of_pos (lp C hbu))
  have hpq := step hp hq (sq_pos_of_pos (rp C (vp C))) (sq_pos_of_pos (rp C (vq C)))
  have h₁ := step hab hpq (mul_pos (sq_pos_of_pos (lp C (au C))) (sq_pos_of_pos (lp C hbu)))
    (mul_pos (sq_pos_of_pos (rp C (vp C))) (sq_pos_of_pos (rp C (vq C))))
  have h₂ := mul_lt_mul_of_pos_of_nonneg' hα ho (rp C (vO C)) (lp C C.zero_u).le
  have h₃ := step h₁ h₂ (mul_pos
    (mul_pos (sq_pos_of_pos (lp C (au C))) (sq_pos_of_pos (lp C hbu)))
    (mul_pos (sq_pos_of_pos (rp C (vp C))) (sq_pos_of_pos (rp C (vq C)))))
    (mul_pos (lp C (αu C)) (rp C (vO C)))
  convert mul_lt_mul_of_pos_right h₃ (rp C (vY C)) using 1 <;>
    simp only [T,part,bill,l,r,fac] <;> ring

theorem compare :
    T C < saving C * (bill C * r C C.Y) := by
  convert compare_core C (later C (vN C) (C.Nδ.trans C.δO)).le using 1
  unfold saving part
  ring

/-- No crossing parameter remains, and d is retained without replacement by k. -/
theorem cost : r C C.d * (l C 0)^4 < bill C * r C C.Y := by
  apply lt_of_mul_lt_mul_left _ (paid C).le
  apply lt_trans _ (compare C)
  convert joint C using 1
  unfold U saving
  ring

end
end SPR.N9.BothValues
