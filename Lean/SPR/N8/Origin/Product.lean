import SPR.N8.Origin.Ratio
import SPR.N8.Reflection.Low

/-!
# Six true and weak odd roots at the last two poles

Both low and high spectra reduce to the same product of odd blocks
at the weak even roots j and k. Each factor is compared on the
appropriate side of that chord. The strict gain at the first true
odd root alone suffices.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound View Chord

noncomputable section

namespace Origin

private theorem strict_first {x j k : ℝ} (hx : 0 < x) (hxj : x < j) (hjk : j < k) :
    k/j < dist j k x := by
  rw [Chord.dist,abs_of_pos (sub_pos.mpr (hxj.trans hjk)),abs_of_pos (sub_pos.mpr hxj),
    div_lt_div_iff₀ (hx.trans hxj) (sub_pos.mpr hxj)]
  linarith only [mul_pos hx (sub_pos.mpr hjk)]

/-- Compare each factor separately, with weak inequalities except at x. -/
theorem six {x i b c j f g k h r s t y z : ℝ} (a : Order x i b c j f g k h)
    (hr : 0 < r) (hrj : r < j) (hby : b < y) (hyc : y < c)
    (hcs : c < s) (hsj : s < j) (hjt : j < t) (htf : t < f) (hfz : f < z) (hzg : z < g) :
    floor j k b c f g <
      dist j k r * dist j k s * dist j k t * (dist j k x * dist j k y * dist j k z) := by
  let D := Chord.dist j k
  have hb := a.bc.trans a.cj
  have hp₁ := dist_pos hb.ne (hb.trans a.jk).ne
  have hp₂ := dist_pos a.cj.ne a.ck.ne
  have hp₃ := dist_pos a.jf.ne' (a.fg.trans a.gk).ne
  have hp₄ := dist_pos (a.jf.trans a.fg).ne' a.gk.ne
  have h₁ : k/j ≤ D r := (dist_zero a.jp a.kp).symm.le.trans (left a.jk hr.le hrj)
  have h₂ := left a.jk hcs.le hsj
  have h₃ := inside hjt htf.le (a.fg.trans a.gk)
  have h₄ := strict_first a.pos a.xj a.jk
  have h₅ := left a.jk hby.le (hyc.trans a.cj)
  have h₆ := inside (a.jf.trans hfz) hzg.le a.gk
  have hp := div_pos a.kp a.jp
  have H : k/j * D c * D f * (k/j * D b * D g) <
      D r * D s * D t * (D x * D y * D z) := by
    have hu := mul_le_mul (mul_le_mul h₁ h₂ hp₂.le (hp.le.trans h₁))
      h₃ hp₃.le (mul_nonneg (hp.le.trans h₁) (hp₂.le.trans h₂))
    have hv := mul_lt_mul_of_pos_right h₄ hp₁
    have hv' := hv.trans_le (mul_le_mul_of_nonneg_left h₅ (hp.trans h₄).le)
    have hw := (mul_lt_mul_of_pos_right hv' hp₄).trans_le
      (mul_le_mul_of_nonneg_left h₆ (mul_nonneg (hp.trans h₄).le (hp₁.le.trans h₅)))
    exact (mul_lt_mul_of_pos_left hw (mul_pos (mul_pos hp hp₂) hp₃)).trans_le
      (mul_le_mul_of_nonneg_right hu ((mul_pos (mul_pos hp hp₁) hp₄).trans hw).le)
  unfold floor
  dsimp only [D] at H
  convert H using 1
  ring

end Origin

namespace Witness.OneEnd

variable {K : Box 8} {W : Witness K} (R : W.OneEnd false)

theorem pole (e : Bool) (n : Fin 6) (hn : n = 1 ∨ n = 3 ∨ n = 5) :
    (R.sheet e).eval (R.root n) = (oddTerm W false).eval (R.root n) := by
  rcases hn with rfl | rfl | rfl <;> simp [eval_sheet,Third.triple]

/-- Both numerators of the ratios are products of the same two actual
odd factors. Their scales cancel separately. -/
theorem odd_ratio (e : Bool) (n : Fin W.chart.rows) :
    let D := Chord.dist (R.root 3) (R.root 5)
    let B := W.band false
    ratio (R.root 3) (R.root 5) (R.sheet e) =
      D (R.root 0) * D (R.root 2) * D (R.root 4) *
      (D (B 1 true) * D (B 3 true) * D (B 5 true)) := by
  have he : ratio (R.root 3) (R.root 5) (R.sheet e) =
      ratio (R.root 3) (R.root 5) (oddTerm W false) := by
    rw [ratio,ratio,R.pole e 3 (by simp),R.pole e 5 (by simp)]
  have hn : od false (oddAxis W.poly) ≠ 0 := by
    intro h
    have hh := (W.weak_odd false n).ne_zero
    simp [h] at hh
  have hc : ratio (R.root 3) (R.root 5) (C (ev false (evenAxis W.poly)).leadingCoeff⁻¹) = 1 := by
    simp [ratio,R.leading.ne']
  dsimp only
  rw [he,oddTerm,ratio_mul,hc,one_mul,ratio_mul,W.ratio_odd,
    ratio_triple hn (od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _)))
      (R.mono (show (0 : Fin 6) < 2 by decide)) (R.mono (show (2 : Fin 6) < 4 by decide))
      (R.odd_zero 0 rfl) (R.odd_zero 2 rfl) (R.odd_zero 4 rfl)]

end Witness.OneEnd
end
end SPR.N8
