import SPR.N9.CarrierGap.Fee

/-!
# Pay for the value at h using the ordinary width itself

Keep the value at the trial point. Replacing it early by its fourth
power bound would discard the common coefficients.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Terminal.Frame Polynomial
variable (M : Layout)

def lateMultiplier (t : ℝ) :=
  LastOdd.late M.low.t M.five.t (M.D.w 6) M.six.t t

theorem late_pos {t : ℝ} (ht : M.D.w 7 ≤ t) : 0 < M.lateMultiplier t :=
  pos_of_mul_pos_left (M.payment_pos ht) (pow_pos M.fourH.pos 4).le

theorem late_raw {t : ℝ} (ht : M.D.w 7 ≤ t) (hp : t ≤ M.seven.t) :
    M.lateMultiplier t * M.oddReading < M.oddAt t := by
  obtain ⟨_, _, ha, he, hv, hx, hk, hn, h₁, h₂, _⟩ := M.last_data
  have hw := M.ok.after false true 0 6 (by decide) (by decide) (by decide) (by decide)
  have hw' := LastOdd.after_h (M.ok.top false true) (M.ok.zpos false true 0) hw ha
    (he.trans (hv.trans (hx.trans hk))) hx hk hn h₁ (h₂.trans_le ht)
  have hl := M.negative_lower ((M.fourH.right 7 (by decide) (by decide)).le.trans ht) hp
  rw [M.ok.edge_eval false true] at hl
  rw [M.odd_reading, mul_left_comm, M.ok.edge_eval false true (M.D.w 6)]
  exact mul_lt_mul_of_pos_left (hw'.trans hl) M.lop

theorem raw_height {t : ℝ} (ht : M.D.w 7 ≤ t) (hp : t ≤ M.seven.t) :
    (M.D.Q false false).eval (M.D.w 6) <
      (M.oddAt (M.D.w 6) + M.oddAt t / M.lateMultiplier t) * M.atH := by
  rw [M.lower_h]
  apply mul_lt_mul_of_pos_right _ M.atH_pos
  exact add_lt_add_right ((lt_div_iff₀ (M.late_pos ht)).mpr
    (by rw [mul_comm]; exact M.late_raw ht hp)) _

theorem loss_first : 0 < M.lossAt M.first.t :=
  mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (M.first.right 3 (by decide) (by decide)))
    (sub_neg.mpr (M.first.right 5 (by decide) (by decide))))
    (sub_pos.mpr (M.first.right 7 (by decide) (by decide)))

namespace Crossing
variable {M} {J K : ℝ[X]} (H : M.Crossing J K)
include H

theorem read_first : M.meter J M.first.t = M.lossAt M.first.t * M.oddAt M.first.t /
    (PinCone.square M.four.t M.fourH.t M.first.t *
      PinCone.square M.seven.t M.sevenH.t M.first.t) := by
  have hs := (M.first.right 4 (by decide) (by decide)).trans
    (M.four.left 4 (by decide) (by decide))
  have hv := PinCone.regular M.order_uv hs
  have he := M.lower_reading M.first.t
  rw [M.first.zero true false (by decide) (by decide), zero_add] at he
  rw [← he, H.early.read]
  exact (mul_div_mul_left _ _ hv.ne').symm

end Crossing
end
end SPR.N9.FreePin.Layout
