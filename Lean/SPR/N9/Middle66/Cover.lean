import SPR.N9.Middle66.Amplitude

/-!
# The effective payment for separating the two sixth contacts
-/
namespace SPR.N9.Middle66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}
open Late66 Twin66.Gaps
variable (T : Marked L) (I : Plot L)

def advance (G : Gaps) := G.g*(G.V+G.Y)*(1+G.i*G.V)

theorem cap_m :
    let G := T.distances I
    G.a*(G.M-G.ω)*(1-G.q*G.M) < (G.M-G.X)*advance G := by
  let G := T.distances I
  have hh := mul_lt_mul_of_pos_left (m_cap T I) G.ip
  rw [scale_b T I] at hh
  apply lt_of_lt_of_le hh
  have he : G.i*(I.W-L.τ) ≤ 1+G.i*G.V := by
    have hw := sub_pos.mpr (L.vp.trans I.pW)
    simp only [G,Marked.distances]
    field_simp
    linarith only [L.τp]
  have ht : G.M-G.X = T.m-L.x := by simp only [G,Marked.distances]; ring
  have hy : G.V+G.Y = L.y := add_sub_cancel ..
  unfold advance
  rw [ht,hy,T.g_eq]
  have hp := sub_pos.mpr (L.xy.trans (L.yh.trans T.hm))
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos (mul_pos hp L.ypos) I.gpos).le,
    mul_pos (mul_pos (mul_pos (mul_pos hp L.τp) G.ip)
      (sub_pos.mpr (L.τv.trans (L.vp.trans I.pW)))) I.gpos]

theorem saved :
    let G := T.distances I
    (G.a-G.R)*(G.M-G.ω) < G.M*advance G := by
  let G := T.distances I
  have hp : 0 < advance G := mul_pos (mul_pos G.gp (add_pos G.vp G.yp))
    (add_pos one_pos (mul_pos G.ip G.vp))
  change (G.a-G.R)*(G.M-G.ω) < _
  rcases le_or_gt G.M G.ω with h|h
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr Ra.le)
      (sub_nonpos.mpr h)) (mul_pos G.mp₀ hp)
  have hu := mul_pos (mul_pos G.ap (sub_pos.mpr h)) (sub_pos.mpr (qm T I))
  unfold Gaps.R
  linarith only [hu,cap_m T I,mul_pos G.xp hp]

end
end SPR.N9.Middle66
