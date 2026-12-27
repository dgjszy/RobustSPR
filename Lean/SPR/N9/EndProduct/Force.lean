import SPR.N9.EndProduct.Jump

/-!
# Transferring a lower-root comparison to the upper odd endpoint
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

namespace Transfer

variable {i d g B L N W o u : ℝ}

theorem force (hg : 0 < g) (hb : g < B) (hl : B < L) (hn : L < N)
    (hw : N < W) (ho : W < o)
    (h₀ : (L-d)*W < u*L*(W-B)) (h₁ : L*o < N*W)
    (ht : u*W*(o-g) ≤ g*(o-W)) : B*L < d*W := by
  have hp := hg.trans (hb.trans hl)
  have he := hn.trans hw
  have hv := hp.trans he
  have hs := hb.trans (hl.trans he)
  have hB := hl.trans he
  have hr := mul_lt_mul_of_pos_right h₀ (mul_pos hv (sub_pos.mpr (hs.trans ho)))
  have hx := mul_le_mul_of_nonneg_right ht (mul_pos hp (sub_pos.mpr hB)).le
  have hi : L*(o-W) < W*(W-L) := by
    linarith only [h₁,mul_pos (sub_pos.mpr hw) hv]
  have hj := mul_lt_mul_of_pos_right hi (mul_pos hg (sub_pos.mpr hB))
  have hk := mul_pos (mul_pos hg hv) (mul_pos (sub_pos.mpr he)
    (show 0 < (o-g)-(W-B) by linarith only [ho,hb]))
  have hy : W*(L-d) < g*(W-L) := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hv (sub_pos.mpr (hs.trans ho))).le
    linarith only [hr,hx,hj,hk]
  linarith only [hy,mul_pos (sub_pos.mpr he) (sub_pos.mpr (hb.trans hl)),
    mul_pos hp (sub_pos.mpr hl)]

theorem middle (hd : d < B) (hl : B < L) (hw : N < W) (hp : 0 < L)
    (he : B*L < d*W) : (B-d)*(N-B)*L < (L-d)*B*(W-L) := by
  linarith only [mul_pos (sub_pos.mpr hl) (sub_pos.mpr he),
    mul_pos (mul_pos (sub_pos.mpr hd) (sub_pos.mpr hw)) hp]

theorem near (hi : i < d) (hd : d < g) (hb : g < B) (hw : B < W)
    (hu : 0 < u) (hp : 0 < d) (hc : u*(d*(g-i)) = g*(d-i)) :
    (g-u*W)*(B-i) < g*(B-d) := by
  have he : (g-u*d)*(d-i) = (g-d)*d*u := by linarith only [hc]
  have hs := mul_pos (mul_pos hu (sub_pos.mpr (hd.trans (hb.trans hw)))) (sub_pos.mpr hi)
  have hh := mul_pos (mul_pos (sub_pos.mpr hb) hp) hu
  have ht := mul_pos (mul_pos (sub_pos.mpr (hd.trans hb))
    (sub_pos.mpr (hd.trans (hb.trans hw)))) hu
  linarith only [he,hs,hh,ht]

end Transfer

end
end SPR.N9.LastSeven.Face
