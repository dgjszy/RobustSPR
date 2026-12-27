import SPR.N9.Roof.Transform
import SPR.N8.Horizontal.Intervals
import SPR.N8.Horizontal.Cancel

/-!
# Physical windows with one extra power
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal

open SPR.N9.Prism (Images)
open Chord Middle

namespace Model

variable {S Q : ℝ[X]} (P : Model S Q)

theorem even_pos {t : ℝ} (hs : P.s < t) (hh : t < P.h) : 0 < even P.toLayout t := by
  have hr := ((P.ra.trans P.ac).trans (P.cv.trans P.vs)).trans hs
  have hl := hh.trans (P.hw.trans (P.wy.trans (P.yj.trans P.jl)))
  exact mul_pos (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hr)
    (sub_neg.mpr hs)) (sub_pos.mpr hh)) (sub_pos.mpr hl)

theorem from_s {t : ℝ} (hs : P.s < t) (hh : t < P.h)
    (h : P.f * upper P.toLayout P.s < P.E.eval P.s) :
    P.p * P.f * even P.toLayout t * upper P.toLayout P.s < S.eval t := by
  have hp := P.vp.trans P.vs
  have hi := h.trans_le (P.ew.mono hp.le hs.le)
  have hx := mul_lt_mul_of_pos_left hi (mul_pos P.pp (P.even_pos hs hh))
  apply lt_of_lt_of_le _ (P.lower₁ _ (hp.trans hs))
  convert hx using 1
  ac_rfl

theorem from_h {t : ℝ} (hs : P.s < t) (hh : t < P.h)
    (h : P.f * upper P.toLayout P.h < P.E.eval P.h) :
    P.p * P.f * even P.toLayout t * upper P.toLayout P.h * t ^ 4 < Q.eval t * P.h ^ 4 := by
  have hp := (P.vp.trans P.vs).trans hs
  have hi := (mul_lt_mul_of_pos_right h (pow_pos hp 4)).trans_le
    (Infinity.growth P.ew.degree P.ew.coeff hp.le hh.le)
  have hx := mul_lt_mul_of_pos_left hi (mul_pos P.pp (P.even_pos hs hh))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (P.lower₀ _ hp)
    (pow_nonneg (hp.trans hh).le 4))
  convert hx using 1 <;> ac_rfl

end Model

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p

theorem pair_price {z t m n r v : ℝ} (hz : -1 ≤ z) (ht : -1 ≤ t)
    (hv : den F z ^ 9 * r = Q.eval P.d * v)
    (he : P.p * P.f * even P.toLayout (arg P.toLayout F z) *
      upper P.toLayout (arg P.toLayout F t) * m < r * n) :
    den F z * (F.left z * F.right t * (den F z ^ 4 * m)) < v * (den F t ^ 4 * n) := by
  have h₁ := row (F := F) hz
  have h₂ := row (F := F) ht
  have hx : den F z^4*even P.toLayout (arg P.toLayout F z) =
      even P.toLayout P.d*F.left z := by
    simpa only [Form,weak,Frame.left,den,arg,one_mul] using
      p.toProjection.weak_form (show 1+F.s*z ≠ 0 from h₁.ne')
  have hy : den F t^4*upper P.toLayout (arg P.toLayout F t) =
      upper P.toLayout P.d*F.right t :=
    p.toProjection.actual_form (show 1+F.s*t ≠ 0 from h₂.ne')
  have ha : den F z^8*(den F z*r) = Q.eval P.d*v := by rw [← mul_assoc,← pow_succ,hv]
  have hb := mul_lt_mul_of_pos_left he h₁
  rw [mul_left_comm (den F z) _ m,← mul_assoc (den F z) r n] at hb
  convert scale_window h₁ h₂ P.pos_d hx hy P.at_d ha hb using 1
  ac_rfl

theorem window₁ (he : P.f * upper P.toLayout P.s < P.E.eval P.s)
    (z : ℝ) (hz : 0 ≤ z) (ht : F.k * z < 1) :
    F.left z * F.right (1 / F.k) * (1 + F.s * z) ^ 4 <
      F.ceiling 1 z * (1 + F.s * (1 / F.k)) ^ 4 := by
  have h₁ := neg_one_lt_zero.trans_le hz
  have h₂ := neg_one_lt_zero.trans (one_div_pos.mpr F.kp)
  have hp := (row (F := F) h₁.le).ne'
  obtain ⟨hu,hv⟩ := p.toProjection.window h₁ ht
  have hx := P.from_s hu hv he
  rw [← p.toProjection.near_root] at hx
  have hq := p.pair_price (m := 1) (n := 1) h₁.le h₂.le (p.s_form (show 1+F.s*z ≠ 0 from hp))
    (by simpa only [mul_one] using! hx)
  simp only [mul_one,den] at hq
  apply lt_of_mul_lt_mul_left _ (show 0 < 1 + F.s*z from row (F := F) h₁.le).le
  have hs := F.sp
  have ht' := P.tp
  have hv' : 1+F.s*P.T*z ≤ 1+F.s*z := by
    linarith only [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs.le P.tt.le) hz]
  have hh : 0 ≤ F.ceiling 1 z := mul_nonneg (mul_nonneg
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  rw [← mul_assoc (1+F.s*z) (F.ceiling 1 z)]
  exact hq.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (C.ceiling zero_le_one hz)
      (show 0 ≤ 1+F.s*P.T*z by positivity) |>.trans
      (mul_le_mul_of_nonneg_right hv' hh)) (by positivity))

end View
end
end SPR.N9.Roof

