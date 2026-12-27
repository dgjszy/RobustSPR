import SPR.N8.Recovery.Compact
import SPR.N8.Recovery.Core

/-!
# Excluding axis zeros at limiting contacts

The two spectra obtained by changing one endpoint are both
nonnegative. If the corresponding reference coordinate vanishes
at a positive contact then both spectra have zero derivative there.
Subtracting forces a double root of a Hurwitz axis.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

/-- Full pairing at a limiting corner, before division by a common factor. -/
def S (e v : Bool) := u.P * u.E e + X * u.Q * u.H v

theorem S_eval (e v : Bool) (x : ℝ) : (u.S e v).eval x =
    u.P.eval x * (u.E e).eval x + x * u.Q.eval x * (u.H v).eval x := by
  rw [S,eval_add,eval_mul,eval_mul,eval_mul,eval_X]

theorem S_nonneg (e v : Bool) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (u.S e v).eval x := by
  cases e
  · rw [u.S_eval]
    exact (u.corner_nonneg v hx).1
  · exact (u.corner_nonneg v hx).2

theorem S_tangent {e v : Bool} {x : ℝ} (hx : 0 < x) (hz : (u.S e v).eval x = 0) :
    (u.S e v).derivative.eval x = 0 := by
  have hm : IsLocalMin (fun y ↦ (u.S e v).eval y) x := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [hz]
    exact u.S_nonneg _ _ (show 0 < y from hy).le
  exact hm.hasDerivAt_eq_zero ((u.S e v).hasDerivAt x)

theorem contact_P_ne {e v : Bool} {x : ℝ}
    (hx : 0 < x) (hz : (u.S e v).eval x = 0) : u.P.eval x ≠ 0 := by
  intro he
  have h (i : Bool) : (u.S i v).derivative.eval x = 0 := by
    apply u.S_tangent hx
    simpa only [u.S_eval,he,zero_mul,zero_add] using hz
  have hd := congrArg (Polynomial.eval x ∘ derivative)
    (show u.S true v - u.S false v = u.P * (u.F - u.A) by
      change u.P * u.F + X * u.Q * u.H v - (u.P * u.A + X * u.Q * u.H v) = _
      ring)
  simp only [Function.comp_apply,map_sub,eval_sub,h,derivative_mul,eval_add,eval_mul,
    he,zero_mul,add_zero,sub_zero] at hd
  exact mul_ne_zero ((u.simple hx).1 he) (sub_pos.mpr (u.even_gap_pos hx.le)).ne' hd.symm

theorem contact_Q_ne {e v : Bool} {x : ℝ}
    (hx : 0 < x) (hz : (u.S e v).eval x = 0) : u.Q.eval x ≠ 0 := by
  intro ho
  have h (i : Bool) : (u.S e i).derivative.eval x = 0 := by
    apply u.S_tangent hx
    simpa only [u.S_eval,ho,mul_zero,zero_mul,add_zero] using hz
  have hd := congrArg (Polynomial.eval x ∘ derivative)
    (show u.S e true - u.S e false = X * u.Q * (u.H true - u.H false) by
      unfold S
      ring)
  simp only [Function.comp_apply,map_sub,eval_sub,h,derivative_mul,eval_add,eval_mul,
    eval_X,ho,mul_zero,zero_mul,add_zero,zero_add,sub_zero] at hd
  exact mul_ne_zero (mul_ne_zero hx.ne' ((u.simple hx).2 ho))
    (sub_pos.mpr (u.odd_gap_pos hx.le)).ne' hd.symm

/-- Actual parity ends never vanish simultaneously. Use the unshifted
source at the translated argument to include all closed faces. -/
theorem separated {x : ℝ} (hx : 0 ≤ x) (e v : Bool)
    (hz : (u.H v).eval x = 0) : (u.E e).eval x ≠ 0 := by
  have ht := add_pos_of_nonneg_of_pos hx (firstEven_pos u.base.stable)
  rw [H,odd,taylor_eval] at hz
  let c := (comparisonEven (numeratorPoly u.base.cert.weak)).eval (x + u.α)
  have h (i : Bool) : 0 < c * (evenEnd K i).eval (x + u.α) :=
    (strict_product_at_root u.base.stable u.base.failed u.base.cert _ ht v i).2 hz
  have ha : 0 < c * (u.E e).eval x := by
    cases e
    · rw [E,even_lower,taylor_eval]
      exact h false
    · change 0 < c * u.F.eval x
      rw [u.upper_eval,A,even_lower,taylor_eval,← evenEnd_gap,eval_sub]
      have h₁ := mul_nonneg (sub_nonneg.mpr u.retained.2) (h false).le
      have h₂ := mul_pos u.retained.1 (h true)
      linarith only [h₁,h₂]
  exact (mul_ne_zero_iff.mp ha.ne').2

theorem contact_H_ne {e v : Bool} {x : ℝ}
    (hx : 0 < x) (hz : (u.S e v).eval x = 0) : (u.H v).eval x ≠ 0 := by
  intro ho
  have he := u.contact_P_ne hx hz
  rw [u.S_eval,ho,mul_zero,add_zero] at hz
  exact mul_ne_zero he (u.separated hx.le e v ho) hz

end
end SPR.N8.Shift.Run
