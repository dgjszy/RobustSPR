import SPR.N9.PeakArc.Image

/-!
# A low quotient at the true root forces a strict high-root constraint

The retained fraction is essential at equality. The comparison uses
the high product in the original coordinates, even though the trigger
is stated after the peak map.
-/

noncomputable section
namespace SPR.N9.PeakArc
open Pencil Pencil.Middle Split Chord9.Free FifthGain
open PeakChart (image den)

variable {M : Face} (q : Secant.Peak M)
local notation "J" => image q
local notation "D" => den q

def trigger : Prop :=
  PeakChart.low (J (r M)) (J (c M)) (J (s M)) (J (e M)) (J (z M)) ≤ 1

theorem positive (ht : trigger q) : 0 < penalty q := by
  have tz := PeakChart.zt q
  have tf := ((fl M).trans (lh M)).trans (PeakChart.ht q)
  have tc := (RiseData.cz M).trans tz
  have cs := PeakChart.strict q (RiseData.cs M) ((sz M).trans tz)
  have fc := sub_pos.mpr (PeakChart.strict q ((cv M).trans (vf M)) tf)
  have rc' := sub_pos.mpr (PeakChart.strict q (rc M) tc)
  have cz := sub_pos.mpr (PeakChart.strict q (RiseData.cz M) tz)
  have rz' := sub_pos.mpr (PeakChart.strict q ((rc M).trans (RiseData.cz M)) tz)
  have ez := sub_pos.mpr (PeakChart.strict q ((eP M).trans (Pz M)) tz)
  have sz' := sub_pos.mpr (PeakChart.strict q (sz M) tz)
  rw [trigger,PeakChart.low,div_le_one (mul_pos cz ez)] at ht
  have h₁ : (J (z M) - J (e M)) * ((J (c M) - J (r M)) / (J (z M) - J (r M))) ≤
      J (s M) - J (e M) := by
    rw [← mul_div_assoc,div_le_iff₀ rz']
    linarith only [ht]
  have h₂ := mul_lt_mul_of_pos_left
    (mul_lt_of_lt_one_right (div_pos rc' rz')
      ((div_lt_one fc).mpr (sub_lt_sub_left cs _))) ez
  exact pos_of_mul_pos_right (by linarith only [transported q,h₁,h₂]) sz'.le

theorem falling (ht : trigger q) : highResidue M < (l M - v M) * (l M - f M) := by
  have hp := (positive q ht).trans_le (discount q)
  by_contra! hr
  have hs : 0 ≤ slopeψ M :=
    sub_nonneg.mpr ((one_le_div (mul_pos (sub_pos.mpr ((vf M).trans (fl M)))
      (sub_pos.mpr (fl M)))).mpr hr)
  rw [amount,max_eq_left (neg_nonpos.mpr hs),zero_mul,zero_div] at hp
  exact (lt_irrefl 0) hp

/-- Combining v > s and f > z removes both contact positions. -/
theorem narrow (ht : trigger q) :
    (K M - z M) * (h M - l M) < (l M - z M) * (h M - s M) := by
  have hs := mul_lt_mul (sub_lt_sub_left (sv M) (l M))
    (sub_le_sub_left ((ig M).trans (gf M)).le (l M)) (sub_pos.mpr (fl M))
    (sub_pos.mpr ((sv M).trans ((vf M).trans (fl M)))).le
  have hi := falling q ht
  unfold highResidue at hi
  linarith only [hi,hs]

end SPR.N9.PeakArc
end
