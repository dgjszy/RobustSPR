import SPR.N8.Data33.Widths

/-!
# The even root gaps at the lower zero and at i
-/

namespace SPR.N8.Data33

noncomputable section

open Polynomial General General.RadiusBound Five


namespace Frame

variable (B : Frame)

def gap := B.i - B.ρ - B.π
def prod := B.ρ * B.π
def debit := B.gap * (B.γ-B.i) - B.prod
def free := B.γ - B.Y - B.gap
def slack := B.O - B.δ - B.free

end Frame

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem prod_pos : 0 < B.prod := mul_pos H.ρp H.πp

theorem iγ : B.i < B.γ := H.iY.trans H.Yg
theorem iδ : B.i < B.δ := H.iγ.trans (H.gn.trans H.nδ)

/-- Take the secant from zero before shifting to a later reference point. -/
theorem debit_bound : B.prod * B.γ ≤ B.debit * (B.δ-B.i) := by
  have h := H.even.mono le_rfl H.ip.le
  have e : B.E B.i - B.E 0 =
      B.i * (B.debit * (B.δ-B.i) - B.prod*B.γ) := by
    simp only [Frame.E,Frame.F,Frame.L,Frame.debit,Frame.gap,Frame.prod,sub_self,
      zero_mul,sub_zero,add_zero,mul_zero]
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ H.ip
  rw [← e]
  exact sub_nonneg.mpr h

theorem debit_pos : 0 < B.debit :=
  pos_of_mul_pos_left ((mul_pos H.prod_pos H.γp).trans_le H.debit_bound)
    (sub_pos.mpr H.iδ).le

theorem gap_pos : 0 < B.gap :=
  pos_of_mul_pos_left (H.prod_pos.trans (sub_pos.mp H.debit_pos)) (sub_pos.mpr H.iγ).le

theorem sum_lt : B.ρ + B.π < B.i := by
  have h := H.gap_pos
  unfold Frame.gap at h
  linarith only [h]

theorem slack_nonneg : 0 ≤ B.slack := by
  unfold Frame.slack Frame.free Frame.gap
  linarith only [H.evenCoeffs.1]

theorem debit_paid : (B.Y+B.i)*B.slack + B.debit ≤ B.free * (B.δ-B.Y) := by
  unfold Frame.slack Frame.free Frame.debit Frame.gap Frame.prod
  linarith only [H.evenCoeffs.2]

theorem free_pos : 0 < B.free := by
  have hp := add_pos_of_nonneg_of_pos (mul_nonneg (add_pos H.Yp H.ip).le H.slack_nonneg)
    H.debit_pos
  exact pos_of_mul_pos_left (hp.trans_le H.debit_paid)
    (sub_pos.mpr (H.Yg.trans (H.gn.trans H.nδ))).le

/-- Prefix product for every pivot from the physical origin to i. -/
theorem product {w : ℝ} (hw : 0 ≤ w) :
    (B.Y-w)*(B.O-w) < (B.γ-w-B.gap)*(B.δ-w) := by
  have h := H.debit_paid
  have e := mul_nonneg (add_nonneg H.ip.le hw) H.slack_nonneg
  have d := H.debit_pos
  unfold Frame.slack Frame.free at h e
  linarith only [h,e,d]

end Valid

end
end SPR.N8.Data33
