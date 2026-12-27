import SPR.N9.Diagonal.Top

/-!
# Root sums above both middle pairs and before the final contact
-/

namespace SPR.N9.Diagonal.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout)


theorem bw : L.b < L.w := L.bu.trans (L.uv.trans L.vw)
theorem by' : L.b < L.y := L.bw.trans L.wy
theorem vζ : L.v < L.ζ := L.vw.trans (L.wy.trans (L.yj.trans L.jζ))
theorem wζS : L.w + L.ζ < L.S := by
  unfold S
  linarith only [L.wγ,L.aα,L.low.pos,L.cβ,L.bc,L.high.pos]

theorem yS : L.y < L.S := by
  linarith only [L.wζS,L.yj,L.jζ,L.late.pos]

theorem Sp : 0 < L.S := L.last.pos.trans L.yS

theorem S₀p : 0 < L.S₀ :=
  add_pos (add_pos (add_pos (L.valid.zpos _ _ _) (L.valid.zpos _ _ _))
    (L.valid.zpos _ _ _)) (L.valid.zpos _ _ _)

theorem sums : L.S₀ - L.S < L.v - L.b + L.q - L.y := by
  unfold S₀ S
  linarith only [L.α₀α,L.γ₀γ,L.bc,L.cβ,L.β₀v,L.ζ₀q,L.yj,L.jζ]

theorem sum_cap : L.S₀ < L.S + L.q := by
  linarith only [L.sums,L.vw,L.wy,L.high.pos]

theorem cross : L.S₀ * (L.b*L.y) < L.S * (L.v*L.q) := by
  have hv := sub_pos.mpr (L.bu.trans L.uv)
  have hq := sub_pos.mpr (L.yp.trans L.pq)
  have hb := L.by'.trans L.yS
  have h₁ := mul_pos (mul_pos hv L.last.pos) (sub_pos.mpr hb)
  have h₂ := mul_pos (mul_pos hq L.high.pos) (sub_pos.mpr L.yS)
  have h₃ := mul_pos (mul_pos hv hq) L.Sp
  have h₄ := mul_lt_mul_of_pos_right L.sums (mul_pos L.high.pos L.last.pos)
  linarith only [h₁,h₂,h₃,h₄]

end
end SPR.N9.Diagonal.Layout

