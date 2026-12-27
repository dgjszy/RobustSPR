import SPR.N9.RootFee.Forced
import SPR.N9.ResiduePair.Transport

/-!
# The two opposite low residues at the fourth and fifth readings

The lower price for the fourth reading supplies the outer distance
plus the actual even deficit. The fifth reading uses the same high pair.
-/

noncomputable section
namespace SPR.N9.ResiduePair
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face)

def S := RootFee.price M * (K M - P M - R M)
def A := (s M - c M) * (s M - e M)
def B := (c M - r M) * (e M - r M)
def C := 1 - highResidue M / ((l M - v M) * (l M - f M))

def balance :=
  A M / ((v M - s M) * (f M - s M)) - B M / ((v M - r M) * (f M - r M))

def residual :=
  A M - B M * share (r M) (s M) (z M) * share (r M) (s M) (l M)

theorem LT : r M < s M := (rc M).trans (RiseData.cs M)

theorem charged : 0 < S M := by
  have hn : 0 < K M - P M - R M := by
    linarith only [RootFee.gap M,show z M < K M from (E M).ik]
  exact mul_pos (mul_pos (inv_pos M) (by norm_num)) hn

theorem signal_gt : S M < signal M (v M) := by
  have hp : 0 < RootFee.price M := mul_pos (inv_pos M) (by norm_num)
  have hl := sub_pos.mpr ((vf M).trans (fl M))
  have hk := sub_pos.mpr ((vf M).trans ((fl M).trans (lk M)))
  have hh := sub_pos.mpr (((vf M).trans (fl M)).trans (lh M))
  have ht := mul_lt_mul_of_pos_right (RootFee.at_v M) (ψ_pos M ((vf M).trans (fl M)))
  have he : RootFee.high M (v M) * ψ M (v M) =
      K M - v M + (z M - P M - R M) := by
    rw [RootFee.high,PeakChart.high,ψ]
    field_simp
  rw [mul_assoc,he] at ht
  unfold S signal
  linarith only [ht,mul_pos hp (sub_pos.mpr (vi M))]

theorem joint :
    signal M (v M) * balance M < (s M - r M) * C M ∧
    S M * balance M ≤ (s M - r M) * max 0 (C M) := by
  apply common (LT M) (vf M) (G_pos M le_rfl) (G_pos M (vf M).le)
    (charged M) (FifthGain.strict M) (signal_gt M)
  · exact secant (LT M) (sv M) (vf M)
      (at_point (LT M) (sv M) (c := c M) (e := e M) rfl)
      (at_point (LT M) ((sv M).trans (vf M)) (c := c M) (e := e M) rfl)
  · have he := high_gap M
    unfold C
    unfold slopeψ at he
    linarith only [he]

theorem positive : 0 < B M :=
  mul_pos (sub_pos.mpr (rc M)) (sub_pos.mpr (((rb M).trans (bR M)).trans (R_e M)))

theorem keep :
    S M * residual M < (s M - r M) * ((v M - s M) * (f M - s M) * max 0 (C M)) :=
  retained (LT M) (sv M) (vi M) ((ig M).trans (gf M)) (fl M) (charged M)
    (positive M) (joint M).2

/-- Neither contact position occurs in this bound. -/
theorem bound :
    S M * residual M <
      (s M - r M) * ((z M - s M) * (l M - s M) *
        saving (s M) (z M) (l M) (highResidue M)) :=
  (keep M).trans_le (mul_le_mul_of_nonneg_left
    (window (sv M) (vi M) ((ig M).trans (gf M)) (fl M) (high_pos M))
    (sub_pos.mpr (LT M)).le)

end SPR.N9.ResiduePair
end
