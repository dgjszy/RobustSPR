import SPR.N9.FifthGain.Width
import SPR.N9.FifthGain.Secant

/-!
# The fifth observed contact bounds the first charge

Use the cubic after removing the zero of the lower even block. The
bound on the odd triple uses the actual nonnegative first position.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face) {t : ℝ}

theorem actual (ht : t < z M) :
    commonFee M t * (pe M * (E M).κ * (N M - t) * (w M 7 - t) * (n M - t)) =
      po M * numerator M t * (g M - t) * (d M - t) := by
  have hp : 0 < pe M := M.lead false
  have hk := (E M).κp
  have h₁ : 0 < N M - t := sub_pos.mpr
    (ht.trans ((E M).ik.trans ((E M).kg.trans ((E M).gd.trans (E M).dn))))
  have h₂ := sub_pos.mpr (lt₇ M ht)
  rw [commonFee,scale,numerator,g,d]
  field_simp

def discountAt (t : ℝ) := (z M - t) * (g M - t) * (d M - t)

theorem first_value :
    commonFee M (a M) * ((c M - a M) * (η M - a M)) * lower M (a M) =
    (r M - a M) * (s M - a M) * ψ M (a M) * discountAt M (a M) := by
  have hz := (ab M).trans (bz M)
  have hn := hz.trans ((E M).ik.trans ((E M).kg.trans ((E M).gd.trans (E M).dn)))
  have hs := mul_pos (mul_pos (mul_pos (show 0 < pe M from M.lead false) (E M).κp)
    (sub_pos.mpr hn)) (sub_pos.mpr (lt₇ M hz))
  have hc := congrArg (fun x : ℝ => x * core M (a M)) (actual M hz)
  have hr := congrArg (fun x : ℝ => x * (g M - a M) * (d M - a M)) (first_eq M)
  dsimp only at hc hr
  have he : commonFee M (a M) *
      (pe M * (E M).κ * (N M - a M) * (w M 7 - a M) * (n M - a M)) * core M (a M) =
      pe M * atA M (a M) * (w M 7 - a M) * (g M - a M) * (d M - a M) := by
    rw [hc,hr]
    ac_rfl
  rw [ψ,← mul_div_assoc,div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr (hz.trans (zl M))).ne']
  apply mul_right_cancel₀ hs.ne'
  simpa only [lower,discountAt,atA,core,N,mul_assoc,mul_left_comm,mul_comm] using he

theorem first_fifth :
    signal M (f M) * ((c M - a M) * (η M - a M)) <
      (r M - a M) * (s M - a M) * ψ M (a M) := by
  have hb := ab M
  have ha := hb.trans ((bR M).trans (Rη M))
  have hz := hb.trans (bz M)
  have hp := mul_pos (sub_pos.mpr (hb.trans (bc M))) (sub_pos.mpr ha)
  have hv := mul_pos (mul_pos (sub_pos.mpr (ar M)) (sub_pos.mpr (hb.trans (b_s M))))
    (ψ_pos M (hz.trans (zl M)))
  have ht := (after M).trans (common_decreasing M (hz.trans ((ig M).trans (gf M))) le_rfl).2
  refine (mul_lt_mul_of_pos_right ht hp).trans ?_
  apply lt_of_mul_lt_mul_right _ (((up_step M ha).1.trans
    ((up_step M ha).2.trans (triple M M.init ha))).le)
  rw [first_value]
  exact mul_lt_mul_of_pos_left (discount M M.init ha) hv

end SPR.N9.FifthGain
end
