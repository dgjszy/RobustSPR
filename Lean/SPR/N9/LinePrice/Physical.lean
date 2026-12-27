import SPR.N9.LinePrice.Price
import SPR.N9.OuterPair.Line
import SPR.N9.TwelveSingle.Radius
import SPR.N9.Quartic115.Forms

/-!
# Physical single-end input to the interpolation lemma

Both leading coefficients are retained, including in the reversed chart.
The global sign of the residual uses its own positive centre.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section
open Polynomial SPR.N8 SPR.N8.Five

variable (C : Chart)

private theorem four_lines (a b c d : ℝ) :
    Form 4 1 (fun t => (t - a) * (t - b) * (t - c) * (t - d)) := by
  simpa only [one_mul] using (((Form.linear a).mul
    (Form.linear b)).mul (Form.linear c)).mul (Form.linear d)

theorem fee_shape :
    Form 4 (C.lead true true - C.lead true false) (fun t => C.E.eval t) := by
  have e : (fun t => C.E.eval t) = (fun t =>
      C.lead true true * ((t - C.ρ) * (t - C.π) * (t - C.γ) * (t - C.δ)) -
      C.lead true false * ((t - C.α) * (t - C.i) * (t - C.k) * (t - C.n))) := by
    funext t
    rw [C.evalE, C.evalF1, C.evalF0]
  rw [e]
  simpa only [mul_one] using
    ((four_lines C.ρ C.π C.γ C.δ).times (C.lead true true)).sub
      ((four_lines C.α C.i C.k C.n).times (C.lead true false))

variable {hs : C.row = 6} {L N : Twin.Pair}

theorem entire_lower (hn : C.Fact N) (t : ℝ) : 0 ≤ N.val t := by
  have hm : 0 < N.m := (Single.contact C hn).mean_pos
  exact (sq_nonneg _).trans (N.lower hm.le _)

theorem split_two (hu : C.Upper hs L) (hn : C.Fact N) (t : ℝ) :
    ((t - C.a) * (t - C.b) * (t - C.m)) ^ 2 * (C.lead true true * L.val t) -
      (C.capture hs L).weak t * C.E.eval t =
      ((t - C.τ) * (t - C.x)) ^ 2 * (C.lead true false * (t - C.y) ^ 2 * N.val t) := by
  have he := C.identity t
  rw [hn, hu, C.high, C.xread hs L] at he
  apply mul_left_cancel₀ C.hp.ne'
  change C.hi * (_ - (C.capture hs L).weak t * C.E.eval t) = _
  rw [mul_sub, ← mul_assoc C.hi ((C.capture hs L).weak t), sub_eq_iff_eq_add]
  conv => rhs; rw [add_comm]
  change C.hi * _ = _ + _
  have e₁ : C.hi * (((t - C.a) * (t - C.b) * (t - C.m)) ^ 2 *
      (C.lead true true * L.val t)) = C.scale true * (C.capture hs L).P t := by
    change _ = C.hi * C.lead true true *
      (L.val t * (t - C.a)^2 * (t - C.b)^2 * (t - C.m)^2)
    simp only [mul_pow, mul_comm, mul_left_comm, mul_assoc]
  have e₂ : C.hi * (((t - C.τ) * (t - C.x)) ^ 2 * (C.lead true false * (t - C.y) ^ 2 *
      N.val t)) = C.scale false * C.fiveLayout.S N t := by
    change _ = C.hi * C.lead true false * (((t - C.x) * (t - C.y))^2 *
      ((t - C.τ)^2 * N.val t))
    simp only [mul_pow, mul_comm, mul_left_comm, mul_assoc]
  rw [e₁, e₂, ← he, add_comm]

/-- Actual six-contact input with a potentially non-monic true block. -/
def pricing (hs : C.row = 6) (L N : Twin.Pair) (hu : C.Upper hs L) (hn : C.Fact N) :
    LinePrice.Data where
  τ := C.τ
  a := C.a
  b := C.b
  x := C.x
  m := C.m
  τp := C.τp.le
  τa := C.τa
  ab := C.ab
  bx := C.bc.trans (C.cd.trans C.dx)
  xm := C.xh.trans C.hm
  L := fun t => C.lead true true * L.val t
  X := (C.capture hs L).weak
  E := fun t => C.E.eval t
  k := C.lead true true
  kp := C.lp _ _
  W := fun t => C.lead true false * (t - C.y) ^ 2 * N.val t
  quadratic := by
    simpa only [mul_one] using (FreePin.Layout.pair_form L).times (C.lead true true)
  weak := four_lines _ _ _ _
  w := C.lead true true - C.lead true false
  w1 := sub_lt_self _ (C.lp _ _)
  width := C.fee_shape
  ray := fun _ ht => mul_nonneg (C.lp _ _).le (L.nn ht.le)
  wide := fun _ ht => (C.width true).pos _ (C.τp.trans_le ht)
  cont := by unfold Twin.Pair.val Twin.quad; fun_prop
  nn := fun t => mul_nonneg (mul_nonneg (C.lp _ _).le (sq_nonneg _)) (C.entire_lower hn t)
  rising := by
    have he := neg_lt_neg (C.positive_line hs)
    unfold firstBlock at he
    rw [← neg_sub C.m C.τ, ← neg_sub C.m C.x, mul_neg, mul_neg, div_neg, div_neg]
    exact he
  spec := C.split_two hu hn

end
end SPR.N9.Pole44.Chart
