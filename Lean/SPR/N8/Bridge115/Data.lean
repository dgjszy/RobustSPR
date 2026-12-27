import SPR.N8.Bridge115.Cuts

/-!
# The two lower and three upper contacts of 01145
-/

namespace SPR.N8.Bridge115

noncomputable section

open Polynomial Five

/-- The first contact may be at the origin. In that case the
double factor of the lower spectrum is still required. -/
structure Data where
  τ : ℝ
  a : ℝ
  b : ℝ
  x : ℝ
  m : ℝ
  τp : 0 ≤ τ
  τa : τ < a
  ab : a < b
  bx : b < x
  xm : x < m
  L : ℝ → ℝ
  X : ℝ → ℝ
  E : ℝ → ℝ
  F : ℝ → ℝ
  W : ℝ → ℝ
  quadratic : Form 2 1 L
  weak : Form 4 1 X
  /-- Quartic width after normalization. For equal leading coefficients this is zero. -/
  w : ℝ
  wp : 0 ≤ w
  w1 : w < 1
  width : Form 4 w E
  upper : Form 4 1 F
  ray : ∀ t, 0 < t → 0 ≤ L t
  wide : ∀ t, τ ≤ t → 0 < E t
  cont : Continuous W
  nn : ∀ t, 0 < t → 0 ≤ W t
  last : ∀ t, m < t → 0 < W t
  first : F τ ≤ E τ
  second : 0 < F a
  third : F b < 0
  fourth : E x < F x
  fifth : F m < 0
  spec : ∀ t, ((t-a)*(t-b)*(t-m))^2 * L t - X t * E t = ((t-τ)*(t-x))^2 * W t

namespace Data

variable (D : Data)

def U (t : ℝ) := (t-D.a)*(t-D.b)*(t-D.m)
def V (t : ℝ) := (t-D.τ)*(t-D.x)
def ratio (t : ℝ) := D.E t / D.U t
def u := (D.ratio D.x - D.ratio D.τ) / (D.x-D.τ)
def A (t : ℝ) := D.u * (t-D.τ) + D.ratio D.τ
def R (t : ℝ) := D.U t * D.A t

theorem τb : D.τ < D.b := D.τa.trans D.ab
theorem τx : D.τ < D.x := D.τb.trans D.bx
theorem τm : D.τ < D.m := D.τx.trans D.xm

theorem A_form : Form 1 D.u D.A := by
  have hc : Form 1 0 (fun _ => D.ratio D.τ) :=
    ⟨C (D.ratio D.τ), by simp, by simp, by simp⟩
  simpa only [mul_one, add_zero, A] using! ((Form.linear D.τ).times D.u).add hc

theorem R_form : Form 4 D.u D.R := by
  simpa only [one_mul, R, U] using!
    (((Form.linear D.a).mul (Form.linear D.b)).mul (Form.linear D.m)).mul D.A_form

theorem Uτ : D.U D.τ < 0 :=
  mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr D.τa) (sub_neg.mpr D.τb))
    (sub_neg.mpr D.τm)

theorem Ux : D.U D.x < 0 :=
  mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (D.ab.trans D.bx)) (sub_pos.mpr D.bx))
    (sub_neg.mpr D.xm)

theorem at_start : D.R D.τ = D.E D.τ := by
  simpa [R, A, ratio] using mul_div_cancel₀ (D.E D.τ) D.Uτ.ne

theorem Ax : D.A D.x = D.ratio D.x := by
  rw [A, u, div_mul_cancel₀ _ (sub_pos.mpr D.τx).ne', sub_add_cancel]

theorem at_fourth : D.R D.x = D.E D.x := by
  rw [R, D.Ax, ratio, mul_div_cancel₀ _ D.Ux.ne]

theorem cuts :
    ∃ B, Form 2 (D.u-D.w) B ∧ ∀ t, D.R t - D.E t = D.V t * B t := by
  have hf := D.R_form.sub D.width
  exact hf.pair (sub_eq_zero.mpr D.at_start) (sub_eq_zero.mpr D.at_fourth) D.τx

end Data

end
end SPR.N8.Bridge115
