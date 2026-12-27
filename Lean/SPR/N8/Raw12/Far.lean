import SPR.N8.Raw12.Even
import SPR.N8.Raw12.Read
import SPR.N8.Raw12.Third

/-!
# Two monotone factors retained in the early price bounds
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem far_Y {t : ℝ} (hi : t < B.i) :
    B.far t * (B.Y - t) = (B.γ - t) * ((B.δ - t) / (B.O - t)) := by
  have h := (sub_pos.mpr (hi.trans H.iY)).ne'
  rw [Frame.far, mul_comm _ (B.O - t), ← div_div, div_mul_cancel₀ _ h, mul_div_assoc]

theorem far_n {t : ℝ} (hi : t < B.i) :
    B.far t * (B.Y - t) / (B.n - t) = (B.γ - t) / (B.n - t) * ((B.δ - t) / (B.O - t)) := by
  rw [H.far_Y hi, div_mul_eq_mul_div]

theorem far_simple : B.far B.b * (B.Y - B.b) < B.n - B.b := by
  rw [H.far_Y H.bi]
  have h := (div_lt_one (sub_pos.mpr (H.bi.trans H.iO))).mpr (sub_lt_sub_right H.dO B.b)
  exact (mul_lt_of_lt_one_right (sub_pos.mpr (H.bi.trans H.iγ)) h).trans
    (sub_lt_sub_right H.gn _)

theorem far_drop {t : ℝ} (hz : B.z < t) (hi : t < B.i) :
    B.far t * (B.Y - t) / (B.n - t) < B.far B.z * (B.Y - B.z) / (B.n - B.z) := by
  rw [H.far_n hi, H.far_n H.zi]
  exact mul_lt_mul_of_pos (drop_pair hz (hi.trans H.iγ) H.gn)
    (drop_pair hz (hi.trans H.iδ) H.dO)
    (div_pos (sub_pos.mpr (hi.trans H.iγ)) (sub_pos.mpr (hi.trans H.in')))
    (div_pos (sub_pos.mpr (H.zi.trans H.iδ)) (sub_pos.mpr (H.zi.trans H.iO)))

theorem far_second : B.far B.a * (B.Y - B.a) < B.far B.z * (B.Y - B.z) := by
  rw [H.far_Y H.ai, H.far_Y H.zi]
  exact mul_lt_mul_of_pos (sub_lt_sub_left H.za _)
    (drop_pair H.za (H.ai.trans H.iδ) H.dO)
    (sub_pos.mpr (H.ai.trans H.iγ))
    (div_pos (sub_pos.mpr (H.zi.trans H.iδ)) (sub_pos.mpr (H.zi.trans H.iO)))

end Valid

end
end SPR.N8.Data33
