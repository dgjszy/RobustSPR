import SPR.N9.TwelveSingle.Rate

/-!
# The exact first-contact identity in shifted distances
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

open Fourth Filter Topology
variable {hs : C.row = 6} {L : Twin.Pair}

def charge := 2/(C.b-C.τ)-1/(C.s-C.τ)+2/(C.m-C.τ)-1/(C.h-C.τ)-1/(C.l-C.τ)

theorem match_head (hu : C.Upper hs L) :
    1/(C.r-C.τ) = 2/(C.a-C.τ) + C.charge - C.initialSlope L + Middle.slope C.E C.τ := by
  have eq (t : ℝ) : (C.S true true).eval t + -(C.P.eval t*C.E.eval t) =
      (C.S true false).eval t := by rw [← C.identity,add_neg_cancel_right]
  have hm : IsLocalMin (fun t => (C.S true true).eval t + -(C.P.eval t*C.E.eval t)) C.τ := by
    simp_rw [eq]
    filter_upwards [lt_mem_nhds C.τp] with t ht
    simp only [C.at_τ]
    exact (C.sheet true false).nonneg t ht.le
  have hp : 0 < (C.S true true).eval C.τ := by
    rw [← C.identity,C.at_τ,zero_add,C.high]
    exact mul_pos (mul_pos C.hp C.light) ((C.width true).pos _ C.τp)
  have ht := (C.upperRate hu).equal C.widthRate hm ((eq _).trans C.at_τ) hp
  rw [← neg_sub C.a C.τ,← neg_sub C.b C.τ,← neg_sub C.m C.τ,← neg_sub C.r C.τ,
    ← neg_sub C.s C.τ,← neg_sub C.h C.τ,← neg_sub C.l C.τ] at ht
  simp only [div_neg] at ht
  unfold charge
  linear_combination ht

theorem budget_slope (hu : C.Upper hs L) :
    C.earlyRatio*(2/(C.a-C.τ)+C.charge) ≤ 1/(C.a-C.τ)+C.earlyRatio*C.initialSlope L := by
  have he : C.earlyRatio*(1/(C.r-C.τ)) = 1/(C.a-C.τ) := by
    have hr := sub_pos.mpr C.τr
    unfold earlyRatio
    field_simp
  rw [C.match_head hu] at he
  have ht : 0 ≤ Middle.slope C.E C.τ := (C.width true).slope_nonneg C.τp
  linarith only [he,mul_nonneg C.earlyPos.le ht]

end
end SPR.N9.Pole44.Chart
