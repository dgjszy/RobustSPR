import SPR.N9.Twin66.Coordinates

/-!
# The old pole separation and harmonic estimate on the new chart
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Middle (Width)
variable {L : Frame}

namespace Gaps

structure Budget (G : Gaps) : Prop where
  price : G.g + G.σ/G.V + 2*G.w + G.q - G.i < G.ℓ
  harmony : 2*(G.H-G.Y) < G.H*(1-G.ℓ*G.Y)
  early : G.δ < (G.g+G.i)*(G.V+G.Y)

end Gaps

namespace Marked
variable (T : Marked L) (I : Plot L)

theorem price :
    let G := T.distances I
    G.g + G.σ/G.V + 2*G.w + G.q - G.i < G.ℓ := by
  dsimp only
  rw [T.g_eq]
  have h := I.entry
  unfold Plot.slope Plot.debt at h
  simp only [distances]
  linarith only [h,show I.g/(L.v+I.g)/L.v = I.g/(L.v*(L.v+I.g)) by rw [div_div,mul_comm L.v]]

private theorem rate_up {h y v m : ℝ} (hy : v < y) (hh : y < h) (hm : h < m) :
    (h-y)/(h-v) < (m-y)/(m-v) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hy.trans hh)) (sub_pos.mpr (hy.trans (hh.trans hm)))]
  linarith only [mul_pos (sub_pos.mpr hy) (sub_pos.mpr hm)]

theorem budget : (T.distances I).Budget := by
  obtain ⟨P⟩ := I.bridge
  obtain ⟨K⟩ := P.remainder
  obtain ⟨F⟩ := K.shape
  have hd := rate_up L.vy L.yh L.hm
  have hh := sub_pos.mpr (L.vy.trans L.yh)
  refine ⟨T.price I,?_,?_⟩
  · have h := (mul_lt_mul_of_pos_left hd (by norm_num : (0:ℝ) < 2)).trans F.compare
    rw [← mul_div_assoc,div_lt_iff₀ hh] at h
    simp only [distances]
    rw [show (L.l-L.y)/(L.l-L.v) = 1 - 1/(L.l-L.v)*(L.y-L.v) by
      have := sub_pos.mpr L.vl
      field_simp
      ring] at h
    linarith only [h]
  · have h := mul_lt_mul_of_pos_right F.early_rate L.ypos
    rw [Plot.rate,mul_comm L.y (L.m-L.v),← div_div,div_mul_cancel₀ _ L.ypos.ne'] at h
    rw [Gaps.δ,T.g_eq]
    simp only [distances,add_sub_cancel]
    convert hd.trans h using 1
    field_simp
    ring

end Marked

end
end SPR.N9.Twin66
