import SPR.N9.FreeCells.Share
import SPR.N9.FreeCells.Risk
import SPR.N9.FreeCells.Mass

/-!
# Transport the share bounds to the odd gap and the fifth position
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

theorem revised_T (h : Fits v t) (r : First f t) (u : Second p t) :
    t.T ≤ val (axes v f p).T := by
  refine upper_lo r.T (le_trans ?_ (ratio_upper unit.ge (addL unit.le
    (share_lower h r u)) (plus_pos _)))
  exact (le_div_iff₀ (add_pos one_pos t.r₁p)).mpr t.t_room.le

theorem charge_refund (t : FreeUnit.Chart) : t.p₀ ≤ t.κ * (1 - 1 / t.ch) := by
  have hh := (div_lt_iff₀ (one_pos.trans t.ch_gt)).mpr t.room_lt
  rw [mul_sub,mul_one,← mul_div_assoc,mul_one]
  linarith only [hh,t.room_eq]

theorem odd_gap (h : Fits v t) (r : First f t) (u : Second p t) :
    t.p₀ ≤ val (axes v f p).p0 := by
  refine upper_lo (le_trans ?_ u.X) (upper_lo ((charge_refund t).trans
    (prod_upper u.kap (diff_upper unit.ge (charge_lower v r u)) ?_)) ?_)
  · linarith only [t.odd_eq,t.ηp,t.ωp]
  · exact sub_nonneg.mpr ((div_le_one (one_pos.trans t.ch_gt)).mpr t.ch_gt.le)
  · exact (by linarith only [t.room_eq] : t.p₀ ≤ t.κ - t.r₁*t.E).trans
      (diff_upper u.kap (prod_lower (share_lower h r u) r.e))


end SPR.N9.FreeCells
end
