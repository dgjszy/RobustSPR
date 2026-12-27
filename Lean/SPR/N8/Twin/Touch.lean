import SPR.N8.Twin.Remote

/-!
# Comparing the two sheets at both retained double zeros
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Neighbour

variable {S Q : ℝ[X]} {P : Data S Q} (F : Neighbour P)

open Early Set Filter

theorem touch {t : ℝ} (hr : P.r < t) (hs : t < P.s) (hz : S.eval t = 0) :
    gap P.s t = 2 * gap P.x t + F.remote t - F.near t := by
  have ht := P.rp.trans hr
  have hx := hs.trans P.sx
  have hy := hx.trans P.xy
  have hh := hs.trans P.sh
  have hl := hh.trans P.hl
  have ha := P.ew.pos _ ht
  have hb : P.p*even P.toLayout t*P.E.eval t < 0 := by
    have h₀ := sub_neg.mpr hr
    have h₁ := sub_pos.mpr hs
    have h₂ := sub_pos.mpr hh
    have h₃ := sub_pos.mpr hl
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg P.pp
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h₀ h₁) h₂) h₃)) ha
  have he := (P.gap t).trans hz
  have hp : 0 < Q.eval t := by linarith only [he,hb]
  have hq := hp
  rw [F.fact] at hq
  have hLM := pos_of_mul_pos_left (pos_of_mul_pos_left hq (sq_nonneg _)) (sq_nonneg _)
  have hL := pos_of_mul_pos_right (pos_of_mul_pos_left hLM (F.M.nn ht.le)) P.qtop.le
  have hM := pos_of_mul_pos_right hLM (mul_nonneg P.qtop.le (F.L.nn ht.le))
  have hf := normalized_deriv_mul (Data.constant (Q.coeff 8) t) (Data.normalized F.L hL)
  have hg := normalized_deriv_mul hf (Data.normalized F.M hM)
  have hi := normalized_deriv_mul hg (normalized_deriv_gap_sq t P.y (sub_pos.mpr hy).ne')
  have hj := normalized_deriv_mul hi (normalized_deriv_gap_sq t P.x (sub_pos.mpr hx).ne')
  have hk := normalized_deriv_mul (normalized_deriv_gap t P.r (sub_ne_zero.mpr hr.ne))
    (normalized_deriv_gap t P.s (sub_pos.mpr hs).ne')
  have hm := normalized_deriv_mul hk (normalized_deriv_gap t P.h (sub_pos.mpr hh).ne')
  have hn := normalized_deriv_mul hm (normalized_deriv_gap t P.l (sub_pos.mpr hl).ne')
  have hd := normalized_deriv_mul (normalized_deriv_mul (Data.constant P.p t) hn) (poly_deriv ha)
  have hmin : IsLocalMin (fun z ↦ Q.eval z+P.p*even P.toLayout z*P.E.eval z) t := by
    filter_upwards [Ioi_mem_nhds ht] with z hx'
    rw [he,P.gap]
    exact P.nonneg z hx'
  simp_rw [F.fact,even] at hmin
  have ht' := hmin.hasDerivAt_eq_zero (hj.add hd)
  unfold even at he
  rw [← F.fact,eq_neg_of_add_eq_zero_right he,neg_mul,← sub_eq_add_neg,← mul_sub,
    mul_eq_zero] at ht'
  have ht₀ := ht'.resolve_left hp.ne'
  rw [show -1/(P.r-t) = 1/(t-P.r) by rw [← neg_sub t P.r,div_neg,neg_div,neg_neg]] at ht₀
  unfold remote near Pair.rate gap
  simp only [div_eq_mul_inv] at ht₀ ⊢
  linarith only [ht₀]

end Neighbour

end
end SPR.N8.Twin
