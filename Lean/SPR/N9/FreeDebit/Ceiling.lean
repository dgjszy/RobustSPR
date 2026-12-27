import SPR.N9.FreeDebit.Margin
import SPR.N9.FreeDebit.Third

/-!
# The height bound before normalizing lengths
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem third_gap : C.k - C.K < 3 * (C.q - C.k) := by
  have hs := C.oddAxis.third_tail
  have he : C.k - C.K < 3 * (C.N - C.k) := by
    change C.oddAxis.γ - C.zero - (C.oddAxis.k - C.zero) <
      3 * (C.oddAxis.n - C.zero - (C.oddAxis.γ - C.zero))
    linarith only [hs]
  linarith only [he,C.Nδ,C.δq]

theorem shift_half : 2 * C.ω < C.v - C.z := by
  have h₀ := sub_pos.mpr C.ωv
  have hh : C.oddGap < C.v - C.z - C.ω := by
    unfold oddGap
    linarith only [C.zη,C.ξπ,C.πi,C.iv]
  have ht := C.gap_square.trans (mul_lt_mul_of_pos_right hh h₀)
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr C.zv).le
  linarith only [ht]

theorem shift_fraction : (2:ℝ) / 3 < (C.v - C.ω) / C.v := by
  rw [lt_div_iff₀ (C.zpos.trans C.zv)]
  linarith only [C.shift_half,C.ωz]

theorem short_gain :
    C.shortRatio * ((C.n - C.z) / (C.i - C.z)) <
      (C.k - C.z) * (C.n - C.z) / ((C.i - C.z) * (C.fifthScale * (C.N - C.z))) := by
  have hk := sub_pos.mpr C.zk
  have hn := sub_pos.mpr (C.zk.trans C.kn)
  have hN := sub_pos.mpr (C.zk.trans (C.kn.trans C.nN))
  have hi := sub_pos.mpr C.zi
  have hp := C.fifthScale_pos
  have hq := sub_pos.mpr C.zq
  have hh : C.fifthScale * (C.N - C.z) < C.q - C.z :=
    (mul_le_of_le_one_left hN.le C.scale_ceiling).trans_lt
      (sub_lt_sub_right (C.Nδ.trans C.δq) C.z)
  rw [shortRatio,div_mul_div_comm,mul_comm (C.q - C.z)]
  exact div_lt_div_of_pos_left (mul_pos hk hn) (by positivity)
    (mul_lt_mul_of_pos_left hh hi)

theorem height_floor : (C.k - C.v) / (C.n - C.z) < C.fifthHeight := by
  rw [fifthHeight,div_lt_div_iff₀ (sub_pos.mpr (C.zk.trans C.kn))
    (sub_pos.mpr (C.zk.trans C.kh))]
  exact mul_lt_mul (sub_lt_sub_right C.kh _) (sub_le_sub_right C.hn.le _)
    (sub_pos.mpr (C.zk.trans C.kh)) (sub_pos.mpr (C.vk.trans C.kh)).le

theorem paid_height :
    C.shortRatio * (2 * (C.k - C.v) / (3 * (C.i - C.z))) < C.coreGain * C.fifthHeight := by
  have hi := sub_pos.mpr C.zi
  have hn := sub_pos.mpr (C.zk.trans C.kn)
  have hs := mul_pos C.shortRatio_pos (div_pos hn hi)
  have ha := mul_lt_mul_of_pos_of_nonneg' C.short_gain C.shift_fraction.le
    (by norm_num : (0:ℝ) < 2 / 3) (hs.trans C.short_gain).le
  have hh := div_pos (sub_pos.mpr C.vk) hn
  refine lt_of_eq_of_lt ?_ (mul_lt_mul ha C.height_floor.le hh C.coreGain_pos.le)
  field_simp

theorem height_limit : 2 * (C.k - C.v) + (C.v - C.z) < 4 * (C.i - C.z) := by
  have h₁ := lt_of_mul_lt_mul_left (C.paid_height.trans C.first_paid) C.shortRatio_pos.le
  have h₂ : (C.v - C.i) / (3 * (C.i - C.z)) < C.earlyLoss := by
    have hk := sub_pos.mpr C.vk
    have hi := sub_pos.mpr C.zi
    rw [earlyLoss,div_lt_div_iff₀ (by positivity) (by positivity)]
    have h : C.k - C.v < 3 * (C.q - C.k) := by linarith only [C.third_gap,C.Kv]
    linarith only [mul_lt_mul_of_pos_right h (mul_pos (sub_pos.mpr C.iv) hi)]
  have he := lt_sub_iff_add_lt.mp h₁
  have h : (2 * (C.k - C.v) + (C.v - C.i)) / (3 * (C.i - C.z)) < 1 := by
    rw [add_div]
    linarith only [h₂,he]
  rw [div_lt_one (mul_pos (by norm_num) (sub_pos.mpr C.zi))] at h
  linarith only [h]


end SPR.N9.FreePin.Layout
end
