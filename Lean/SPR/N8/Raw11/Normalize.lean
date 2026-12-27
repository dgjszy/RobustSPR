import SPR.N8.Raw11.Early
import SPR.N8.Head11Gain.Long

/-!
# The root and gain ratios in the first word
-/

namespace SPR.N8.Data33

noncomputable section

namespace Frame

variable (B : Frame)
def initial : Head11Gain.Frame where
  a := B.a / B.s
  b := B.b / B.s
  c := B.c / B.s
  η := B.η / B.s
  ξ := B.ξ / B.s
  π := B.π / B.s
  i := B.i / B.s
  n := B.n / B.s
  z := B.r / B.a
  β := B.G / B.W B.ξ

end Frame

namespace Valid

variable {B : Frame} (H : Valid B)
include H

theorem initial_r : B.initial.r = B.r / B.s := by
  have ha := H.ap
  simp only [Frame.initial, Head11Gain.Frame.r]
  field_simp

theorem initial_J (t : ℝ) : B.initial.J (t / B.s) = B.J t / B.s := by
  rw [Head11Gain.Frame.J, H.initial_r]
  simp only [Frame.initial, ← sub_div, show 1 - t / B.s = (B.s - t) / B.s by
    rw [sub_div, div_self H.sp.ne']]
  simp only [Frame.J, div_mul_div_comm]
  have hs := H.sp
  field_simp

theorem initial_price (h : First B) :
    B.initial.β * B.initial.c * (B.initial.i - B.initial.a) < B.initial.z * B.initial.i := by
  have hp := H.ap
  have hs := H.sp
  simp only [Frame.initial]
  field_simp
  have he := H.beta_cost h
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

theorem initial_gain (h : First B) :
    B.initial.η * (B.initial.i - B.initial.π + (B.initial.ξ - B.initial.η)) <
      B.initial.rate * B.initial.a * B.initial.i := by
  have hp := H.ap
  have hs := H.sp
  have hc := H.cpos
  simp only [Frame.initial, Head11Gain.Frame.rate]
  field_simp
  have h₀ := H.gain_cost h
  unfold Frame.shift at h₀
  linarith only [h₀]

theorem initial_distance : B.initial.a * B.initial.π <
    B.initial.I * (B.initial.n - B.initial.i) := by
  have hs := H.sp
  simp only [Frame.initial, Head11Gain.Frame.I]
  field_simp
  have h := H.distance_gap
  unfold Frame.gap at h
  linarith only [h, mul_pos (sub_pos.mpr H.ar) (sub_pos.mpr H.in'),
    mul_pos (sub_pos.mpr H.ar) H.πp]

end Valid

end
end SPR.N8.Data33
