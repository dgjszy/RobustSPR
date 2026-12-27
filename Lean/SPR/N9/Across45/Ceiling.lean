import SPR.N9.Across45.Ten

/-!
# A scale-free exclusion valid in both orientations
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

/-- Combined root-distance and window constraint. The point lies strictly
above k under the contrary inequality, even if no order of h and k is given. -/
theorem ceiling :
    (L.p-L.d)*(L.h-L.d)*(L.v-L.u) < 10*(L.h-L.v)*(L.d-L.u)^2 := by
  by_contra! h
  let A := L.d-L.u
  let D := L.d-L.v
  let H := L.h-L.v
  let P := L.p-L.d
  let g := A*D/P
  have hd : 0 < D := sub_pos.mpr L.vd
  have ha : D < A := sub_lt_sub_left L.uv _
  have hh : D < H := sub_lt_sub_right (L.dx.trans L.xh) _
  have hp : 0 < P := sub_pos.mpr (L.dx.trans (L.xy.trans (L.ym.trans L.mp)))
  have hg : 0 < g := div_pos (mul_pos (hd.trans ha) hd) hp
  have hgp : g*P = A*D := div_mul_cancel₀ _ hp.ne'
  have h₀ : P*(H-D)*(A-D) ≥ 10*H*A^2 := by
    unfold P H D A; linarith only [h]
  have h₁ : 10*H*A*g ≤ (H-D)*(A-D)*D := by
    apply le_of_mul_le_mul_right _ hp
    linear_combination D*h₀ + (10*H*A)*hgp
  obtain ⟨hi,hb⟩ := ten_aux hd ha hh hg h₁
  have ht : L.d+2*g < L.h := by unfold H D at hi; linarith only [hi]
  have hw := L.window (show L.d < L.d+2*g by linarith only [hg]) ht
  have hk : L.k-L.d < g := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [hgp]
    exact L.reach
  have hw' : (H-D-2*g)*(2*g-(L.k-L.d))*P*(D+2*g)*(A-D) <
      H*(2*g)^2*(P+A)*(2*(A+g)) := by
    unfold P H D A
    unfold len at hw
    linarith only [hw]
  have h₂ : 8*H*g*(D+g)*(A+g)*g*P = H*(2*g)^2*(P+A)*(2*(A+g))*D := by
    linear_combination (8*H*g^2*(A+g))*hgp
  have hx := mul_pos (mul_pos (sub_pos.mpr hi) hp)
    (mul_pos (add_pos hd (by positivity : 0 < 2*g)) (sub_pos.mpr ha))
  linarith only [mul_le_mul_of_nonneg_right hb (mul_pos hg hp).le,h₂,
    mul_lt_mul_of_pos_right hw' hd,
    mul_lt_mul_of_pos_left hk (mul_pos hd hx)]

end
end SPR.N9.Across45.Layout
