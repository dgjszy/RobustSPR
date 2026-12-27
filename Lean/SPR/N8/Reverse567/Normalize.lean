import SPR.N8.Reverse567.Frame
import SPR.N8.Reverse567.Amplitude

/-!
# One normalization for all four physical spectra
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

open General General.RadiusBound Middle View

variable {K : Box 8} {W : Witness K}
  {z a b u v x y p q : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right z a b u v x y p q)

def base (_W : Witness K) := (E K true false).leadingCoeff

theorem leading (W : Witness K) (e : Bool) : 0 < (E K true e).leadingCoeff :=
  ((W.even_four true e).top (E_zero W.stable _ _) (W.band_pos _ _ _)).1

/-- Both even and both odd reconstructions have the same denominators. -/
structure Origin (W : Witness K) (B : Frame) (m : ℝ) : Prop where
  mp : 0 < m
  even : ∀ e t, base W * B.even e t = (E K true e).eval t
  odd : ∀ o t, scale W * B.odd o t = m * (H K true o).eval t

theorem normalize (m : ℝ) (hm : 0 < m) :
    ∃ B : Frame, B.toLayout = place R h ∧ Origin W B m := by
  have hs := (amplitudes R h).2.1
  let g (o : Bool) := m * -(H K true o).coeff 3 / scale W
  have hg (o : Bool) : 0 < g o :=
    div_pos (mul_pos hm (neg_pos.mpr (H_top _ _ W.stable _))) hs
  have hb : 0 < base W := leading W false
  let B : Frame := ⟨place R h,(E K true true).leadingCoeff / base W,
    g false,g true,div_pos (leading W true) hb,hg _,hg _⟩
  refine ⟨B,rfl,hm,fun e t => ?_,fun o t => ?_⟩
  · rw [Lower44.value W]
    cases e
    · rfl
    · change base W * (_ / base W * Lower44.trueE W true true t) = _
      rw [← mul_assoc,mul_div_cancel₀ _ hb.ne']
  · rw [W.odd_factor]
    cases o
    · change scale W * (g false * Lower44.trueH W true false t) = _
      dsimp only [g]
      rw [← mul_assoc,mul_div_cancel₀ _ hs.ne',mul_assoc]
      rfl
    · change scale W * (g true * Lower44.trueH W true true t) = _
      dsimp only [g]
      rw [← mul_assoc,mul_div_cancel₀ _ hs.ne',mul_assoc]
      rfl

variable {B : Frame} {m : ℝ}

theorem Origin.evenWidth (M : Origin W B m) (t : ℝ) :
    base W * B.E t = (ev true (evenWidth K)).eval t := by
  rw [← even_gap,eval_sub,← M.even,← M.even,← mul_sub]
  rfl

theorem Origin.oddWidth (M : Origin W B m) (t : ℝ) :
    scale W * B.D t = m * (D K true).eval t := by
  rw [← eval_gap,mul_sub,← M.odd,← M.odd,← mul_sub]
  rfl

theorem spectrumValue (M : Origin W B m) (hb : B.toLayout = place R h)
    (hm : ∀ t, t * (od true (oddAxis W.poly)).eval t = m * (place R h).T t)
    (e o : Bool) (t : ℝ) :
    scale W * B.corner e o t = (spectrum K W.poly true e o).eval t := by
  rw [View.spectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X,hm,
    (amplitudes R h).2.2.2 t,← hb,← M.even]
  unfold Frame.corner
  rw [mul_add, mul_left_comm (scale W) (B.T t), M.odd]
  unfold scale base
  ring

end
end SPR.N8.Reverse567
