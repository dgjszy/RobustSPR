import SPR.N9.NewtonBound.Spread
import SPR.N9.NewtonBound.Input
import SPR.N9.PinCone.Layout

/-!
# Use the same remainder at every point of the physical carrier
-/
namespace SPR.N9.FreePin.Layout.Crossing
noncomputable section
open NewtonBound Set Shift Polynomial PinCone
variable {M : Layout} {J K : ℝ[X]} (H : M.Crossing J K)
include H

/-- Two powers are left after inserting the entire ordinary even width. -/
theorem bounded :
    ∃ R, Form M.seven.t 2 (poles M.seven.t M.sevenH.t) R ∧
      ∀ t ∈ M.band, M.meter J t = M.meter J (M.D.w 6) + (t - M.D.w 6) * R t := by
  have hd : (M.D.W true).natDegree ≤ 4 :=
    natDegree_sub_le_of_le (M.ok.deg _ _) (M.ok.deg _ _)
  obtain ⟨f, hf, ef⟩ := prepare hd (M.ok.widths true) M.ok.lead M.order_pq
    (M.sevenH.right 8 (by decide) (by decide))
  have hp := M.order_vx.trans (M.order_xy.trans M.order_yp)
  have hw : M.four.t ∈ M.band := ⟨M.four.pos, M.order_uv.trans hp⟩
  have hv : M.fourH.t ∈ M.band := ⟨M.fourH.pos, hp⟩
  have hg : ContinuousOn (M.meter J) M.band := by
    refine J.continuous.continuousOn.div ?_ (fun _ ht => (regular M.order_pq ht.2).ne')
    unfold square
    fun_prop
  have eq (t : ℝ) (ht : t ∈ M.band) :
      K.eval t = (M.D.w 6 - t) * ((t - M.D.w 2) * (t - M.D.w 4) * f t) +
        ((t - M.four.t) * (t - M.fourH.t)) ^ 2 * M.meter J t := by
    rw [PinCone.read M.ok H.early H.late M.order_pq t ht.2, ef t ht]
    unfold PinCone.bill plain meter PinCone.square
    ring
  obtain ⟨c, R, hR, e⟩ := spread H.late.sheet.degree hf
    (M.four.left 2 (by decide) (by decide)) (M.four.left 4 (by decide) (by decide))
    hg hw hv eq
  have eh := e _ M.hh_mem
  rw [sub_self, zero_mul, add_zero] at eh
  exact ⟨R, hR, fun t ht => by rw [eh]; exact e t ht⟩

end
end SPR.N9.FreePin.Layout.Crossing
