import SPR.N8.Twin.Chords

/-!
# Moving the origin to the first even root

Once the early chord rises at this new base, the last pair can be
handled by divided differences alone.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

def block (A B : Pair) (r t : ℝ) := A.val t*B.val t/(t-r)

variable {A B : Pair} {a b x y r : ℝ}

theorem shifted_chord (A : Pair) (r x y : ℝ) :
    A.val y * (x - r) - A.val x * (y - r) = (y - x) * ((x - r) * (y - r) - A.val r) := by
  unfold Pair.val quad
  ring

/-- If the other quadratic does not descend, the intercept must be large. -/
theorem intercept (hp : 0 < x) (hr : r < x) (hxy : x < y) (hm : 2 * A.m ≤ x + y)
    (h : block A B r y < block A B r x) : (x - r) * (y - r) < B.val r := by
  have h₁ := A.nn hp.le
  have h₂ := B.nn (hp.trans hxy).le
  have h₃ : A.val x ≤ A.val y := by
    rw [← sub_nonneg,A.delta]
    exact mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr hm)
  by_contra! he
  have h₄ : B.val x*(y-r) ≤ B.val y*(x-r) := by
    rw [← sub_nonneg,shifted_chord]
    exact mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr he)
  rw [block,block,div_lt_div_iff₀ (sub_pos.mpr (hr.trans hxy)) (sub_pos.mpr hr),
    mul_assoc,mul_assoc] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left h₄ h₁ |>.trans
    (mul_le_mul_of_nonneg_right h₃ (mul_nonneg h₂ (sub_nonneg.mpr hr.le))))

theorem increases (ha : 0 < a) (hr : r < a) (hab : a < b)
    (hp : (a - r) * (b - r) ≤ B.val r) (he : block A B r a < block A B r b) :
    2 * A.m < a + b := by
  have h₁ := A.nn ha.le
  have h₂ := B.nn (ha.trans hab).le
  by_contra! hn
  have h₃ : A.val b ≤ A.val a := by
    rw [← sub_nonpos,A.delta]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) (sub_nonpos.mpr hn)
  have h₄ : B.val b*(a-r) ≤ B.val a*(b-r) := by
    rw [← sub_nonpos,shifted_chord]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) (sub_nonpos.mpr hp)
  rw [block,block,div_lt_div_iff₀ (sub_pos.mpr hr) (sub_pos.mpr (hr.trans hab)),
    mul_assoc,mul_assoc] at he
  exact he.not_ge ((mul_le_mul_of_nonneg_right h₃
    (mul_nonneg h₂ (sub_nonneg.mpr hr.le))).trans (mul_le_mul_of_nonneg_left h₄ h₁))

def shift (A : Pair) (h : 0 ≤ r) (p : 0 < A.val r) : Pair where
  m := A.m-r
  p := A.val r
  pp := p
  ray := by
    intro t ht
    have hh := A.nn (add_nonneg ht h)
    unfold Pair.val quad at hh ⊢
    linarith only [hh]

theorem shift_eq (A : Pair) (h : 0 ≤ r) (p : 0 < A.val r) (t : ℝ) :
    (shift A h p).val (t - r) = A.val t := by
  simp only [shift,Pair.val,quad]
  ring

end
end SPR.N8.Twin
