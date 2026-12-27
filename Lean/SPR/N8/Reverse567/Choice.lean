import SPR.N8.Reverse567.Gain
import SPR.N8.Reverse567.Curve

/-!
# The two pivot choices and a common strict gain bound
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

/-- The equality case belongs to the u branch. -/
def Pivot (B : Frame) (w : ℝ) :=
  (w = B.u ∧ B.U B.u ≤ 1) ∨ (w = B.s ∧ 1 < B.U B.u)

theorem existsPivot (B : Frame) : ∃ w, B.Pivot w := by
  rcases le_or_gt (B.U B.u) 1 with h|h
  · exact ⟨B.u,.inl ⟨rfl,h⟩⟩
  · exact ⟨B.s,.inr ⟨rfl,h⟩⟩

variable {w : ℝ} (P : B.Pivot w)

theorem Pivot.bounds (P : B.Pivot w) : B.s ≤ w ∧ w ≤ B.u := by
  rcases P with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨B.su.le,le_rfl⟩
  · exact ⟨le_rfl,B.su.le⟩

theorem Pivot.pw (P : B.Pivot w) : 0 < w := B.sp.trans_le P.bounds.1

theorem Pivot.pπ (P : B.Pivot w) : B.π < w := B.πs.trans_le P.bounds.1

theorem Pivot.pα (P : B.Pivot w) : B.α < w := B.αs.trans_le P.bounds.1

theorem Pivot.wi (P : B.Pivot w) : w < B.i := P.bounds.2.trans_lt B.ui

theorem Pivot.ws (P : B.Pivot w) : 0 < B.W w := Wpos P.bounds.2

theorem Pivot.pricePos (P : B.Pivot w) : 0 < B.price w :=
  mul_pos P.ws (sub_pos.mpr ((div_lt_one P.pw).mpr P.pα))

/-- A divided difference for U. The product stays finite if c=ξ. -/
theorem divU {t : ℝ} (ht : B.u < t) :
    B.U t - B.U B.u =
      (t - B.u) / (t - B.c)
      * (1 - B.U B.u + (B.ξ - B.r) * (B.s - B.ξ) / ((B.u - B.ξ) * (t - B.ξ))) := by
  have hc := sub_pos.mpr (B.cs.trans B.su)
  have hd := sub_pos.mpr (B.cs.trans (B.su.trans ht))
  have hξ := sub_pos.mpr B.ξu
  have hξ' := sub_pos.mpr (B.ξu.trans ht)
  unfold U
  field_simp
  ring

theorem increase {t : ℝ} (ht : B.u < t) (hu : B.U B.u ≤ 1) : B.U B.u < B.U t := by
  apply sub_pos.mp
  rw [divU ht]
  exact mul_pos (div_pos (sub_pos.mpr ht) (sub_pos.mpr (B.cs.trans (B.su.trans ht))))
    (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu)
      (div_pos (mul_pos (sub_pos.mpr (B.ra.trans B.aξ)) (sub_pos.mpr B.ξs))
        (mul_pos (sub_pos.mpr B.ξu) (sub_pos.mpr (B.ξu.trans ht)))))

theorem beyond {t : ℝ} (ht : B.u < t) (hu : 1 < B.U B.u) : 1 < B.U t := by
  have hd := sub_pos.mpr (upperF hu)
  rw [U,one_lt_div (mul_pos (sub_pos.mpr (B.cs.trans B.su)) (sub_pos.mpr B.ξu))] at hu
  rw [U,one_lt_div (mul_pos (sub_pos.mpr (B.cs.trans (B.su.trans ht)))
    (sub_pos.mpr (B.ξu.trans ht)))]
  linarith only [hu,mul_pos (sub_pos.mpr ht) hd]

include H P

theorem Data.gain {t : ℝ} (ht : B.u < t) : B.G < B.price w * B.U t := by
  rcases P with ⟨rfl,hu⟩|⟨rfl,hu⟩
  · exact H.uPrice.trans (mul_lt_mul_of_pos_left (increase ht hu)
      (Pivot.pricePos (.inl ⟨rfl,hu⟩)))
  · exact (H.sPrice hu).trans_lt (lt_mul_of_one_lt_right
      (Pivot.pricePos (.inr ⟨rfl,hu⟩)) (beyond ht hu))

end Frame

end
end SPR.N8.Reverse567
