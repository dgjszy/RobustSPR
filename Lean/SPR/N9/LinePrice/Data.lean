import SPR.N8.Bridge115.Cuts

/-!
# An interpolation lemma for positive slope, with arbitrary spectral scale
-/

namespace SPR.N9.LinePrice

noncomputable section

open Polynomial SPR.N8.Five

/-- The lower quotient is nonnegative on the whole real axis.
This allows the left zero of the auxiliary quadratic to be negative. -/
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
  k : ℝ
  kp : 0 < k
  W : ℝ → ℝ
  quadratic : Form 2 k L
  weak : Form 4 1 X
  /-- Quartic width after normalization. For equal leading coefficients this is zero. -/
  w : ℝ
  w1 : w < k
  width : Form 4 w E
  ray : ∀ t, 0 < t → 0 ≤ L t
  wide : ∀ t, τ ≤ t → 0 < E t
  cont : Continuous W
  nn : ∀ t, 0 ≤ W t
  rising : E τ / ((τ - a) * (τ - b) * (τ - m)) < E x / ((x - a) * (x - b) * (x - m))
  spec : ∀ t, ((t - a) * (t - b) * (t - m)) ^ 2 * L t - X t * E t = ((t - τ) * (t - x)) ^ 2 * W t

namespace Data

variable (D : Data)

def U (t : ℝ) := (t - D.a) * (t - D.b) * (t - D.m)
def V (t : ℝ) := (t - D.τ) * (t - D.x)
def ratio (t : ℝ) := D.E t / D.U t
def u := (D.ratio D.x - D.ratio D.τ) / (D.x - D.τ)
def A (t : ℝ) := D.u * (t - D.τ) + D.ratio D.τ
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

theorem up : 0 < D.u :=
  div_pos (sub_pos.mpr D.rising) (sub_pos.mpr D.τx)

theorem Ax_neg : D.A D.x < 0 := by
  rw [D.Ax, ratio]
  exact div_neg_of_pos_of_neg (D.wide _ D.τx.le) D.Ux

def pivot := D.x - D.A D.x / D.u

theorem right : D.x < D.pivot := by
  unfold pivot
  linarith only [div_neg_of_neg_of_pos D.Ax_neg D.up]

theorem line (t : ℝ) : D.A t = D.u * (t - D.pivot) := by
  have hn := D.up.ne'
  unfold pivot A
  field_simp
  ring

theorem cuts :
    ∃ B, Form 2 (D.u - D.w) B ∧ ∀ t, D.R t - D.E t = D.V t * B t := by
  have hf := D.R_form.sub D.width
  exact hf.pair (sub_eq_zero.mpr D.at_start) (sub_eq_zero.mpr D.at_fourth) D.τx

end Data

end
end SPR.N9.LinePrice
