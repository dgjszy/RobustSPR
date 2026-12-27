import SPR.N9.FreeMass.Angle
import SPR.N9.FreeMass.Physical

/-!
# Lower bound from the odd width before paying for the two weak-root factors
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def coreGain := (C.k - C.z) * (C.n - C.z) / ((C.i - C.z) * (C.fifthScale * (C.N - C.z))) *
  ((C.v - C.ω) / C.v)

theorem strict_gap : C.ω * (C.ξ - C.z) < C.oddGap * (C.K - C.z) := by
  have hh := mul_lt_mul_of_pos_left (sub_lt_sub_left C.ωz C.ξ) C.origin
  exact hh.trans (C.ω_bound.trans (mul_lt_mul_of_pos_left
    (sub_lt_sub_left C.zη C.K) C.oddGap_pos))

theorem ωξ : C.ω < C.ξ - C.z := by
  have hh : 0 < C.ξ - C.η - C.ω := C.oddGap_pos
  linarith only [hh,C.zη]

theorem ωv : C.ω < C.v - C.z :=
  C.ωξ.trans (sub_lt_sub_right (C.ξπ.trans (C.πi.trans (C.iK.trans C.Kv))) _)

theorem gap_square : C.ω ^ 2 < C.oddGap * (C.v - C.z - C.ω) := by
  have h : C.K - C.ξ + C.oddGap < C.v - C.z - C.ω := by
    unfold oddGap
    linarith only [C.zη,C.Kv]
  have hh := mul_lt_mul_of_pos_left (C.ωz.trans C.zη) C.origin
  rw [sq]
  exact hh.trans (C.second_bound.trans (mul_lt_mul_of_pos_left h C.oddGap_pos))

theorem core_floor :
    (C.i - C.z + C.oddGap) / (C.i - C.z) * ((C.v - C.ω) / C.v) < C.coreGain := by
  have hn := sub_pos.mpr (C.zv.trans (C.vk.trans (C.kn.trans C.nN)))
  have hi := sub_pos.mpr C.zi
  have he := mul_pos C.fifthScale_pos hn
  have ht := div_pos (sub_pos.mpr (C.ωz.trans C.zv)) (C.zpos.trans C.zv)
  apply mul_lt_mul_of_pos_right _ ht
  rw [mul_comm (C.i - C.z) (C.fifthScale * (C.N - C.z)),← div_div]
  apply div_lt_div_of_pos_right _ hi
  rw [lt_div_iff₀ he]
  have hs := mul_lt_mul_of_pos_right (add_lt_add_left
    (sub_lt_sub_right C.iK C.z) C.oddGap) he
  linarith only [hs,C.odd_price]

theorem core_ratio :
    ((C.v - C.z) ^ 2 - (C.v - C.z) * C.ω + C.ω ^ 2) / ((C.v - C.z) ^ 2 - C.ω ^ 2) < C.coreGain := by
  have hh := FreeMass.scaled_lt C.origin C.ωz (sub_pos.mpr C.zi)
    (sub_lt_sub_right (C.iK.trans C.Kv) C.z) C.oddGap_pos
  rw [sub_add_cancel] at hh
  exact (FreeMass.ratio_lt C.origin C.ωv C.gap_square).trans (hh.trans C.core_floor)

theorem core_constant : (866:ℝ) / 1000 < C.coreGain :=
  (FreeMass.ratio_floor C.origin C.ωv).trans C.core_ratio


end SPR.N9.FreePin.Layout
end
