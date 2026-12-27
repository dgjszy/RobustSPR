import SPR.N9.EndProduct.Force

/-!
# The exterior product comparison in a translated coordinate
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

namespace Transfer

variable {i d g B L N W o u : ℝ}

theorem compare (hp : 0 < i) (hi : i < d) (hd : d < g)
    (hb : g < B) (hl : B < L) (hn : L < N) (hw : N < W) (ho : W < o)
    (hu : 0 < u) (hc : u*(d*(g-i)) = g*(d-i))
    (h₀ : (L-d)*W < u*L*(W-B)) (h₁ : L*o < N*W)
    (h₂ : B^2*(W-L)*(o-W) < W^2*(B-i)*(N-B)) :
    g*(o-W) < u*W*(o-g) := by
  by_contra! ht
  have hg := hp.trans (hi.trans hd)
  have hB := hg.trans hb
  have hL := hB.trans hl
  have hW := hL.trans (hn.trans hw)
  have bw := hl.trans (hn.trans hw)
  have hy := force hg hb hl hn hw ho h₀ h₁ ht
  have hm := middle (hd.trans hb) hl hw hL hy
  have hs := near hi hd hb bw hu (hp.trans hi) hc
  have hv : u*W*(W-g) ≤ (g-u*W)*(o-W) := by linarith only [ht]
  have hz := sub_pos.mpr (hb.trans bw)
  have hk := sub_pos.mpr (hn.trans hw)
  have hx := pos_of_mul_pos_left ((mul_pos (mul_pos hu hW) hz).trans_le hv)
    (sub_pos.mpr ho).le
  have hq : u*(W-g)*B*L < g*W*(L-d) := by
    apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos hW hB) hk).le
    have h₃ := mul_le_mul_of_nonneg_left hv
      (mul_pos (mul_pos (sq_pos_of_pos hB) hk) hL).le
    have h₄ := mul_lt_mul_of_pos_left h₂ (mul_pos hx hL)
    have h₅ := mul_lt_mul_of_pos_right hs
      (mul_pos (mul_pos (sq_pos_of_pos hW) (sub_pos.mpr (hl.trans hn))) hL)
    have h₆ := mul_lt_mul_of_pos_left hm (mul_pos hg (sq_pos_of_pos hW))
    linarith only [h₃,h₄,h₅,h₆]
  linarith only [hq,mul_lt_mul_of_pos_right h₀ hg,
    mul_pos (mul_pos hu hL) (mul_pos hW (sub_pos.mpr hb))]

end Transfer

theorem transferred : (M.g-M.a)*(M.o-M.W) < M.loss*(M.W-M.a)*(M.o-M.g) := by
  have he := Transfer.compare (sub_pos.mpr M.ai) (sub_lt_sub_right M.id' M.a)
    (sub_lt_sub_right M.dg M.a) (sub_lt_sub_right M.gB M.a)
    (sub_lt_sub_right M.BL M.a) (sub_lt_sub_right M.LN M.a)
    (sub_lt_sub_right M.NW M.a) (sub_lt_sub_right M.Wo M.a) M.loss_pos
  simp only [sub_sub_sub_cancel_right] at he
  exact he M.loss_eq (M.loss_bound.trans (mul_lt_mul_of_pos_left (sub_lt_sub_left M.Bp M.W)
    (mul_pos M.loss_pos (sub_pos.mpr (M.ag.trans M.gL))))) M.paired M.displacement

end
end SPR.N9.LastSeven.Face
