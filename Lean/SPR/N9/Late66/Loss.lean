import SPR.N9.Late66.Unit

/-!
# A square controls the loss at both low root ratios
-/
namespace SPR.N9.Late66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}

open Twin66.Gaps

theorem delta (G : Gaps) :
    1/(1+G.d)-1/(1+G.b) ≥ G.e/(1+G.b)^2 := by
  have hp := G.dp
  have hb := G.bp
  rw [Gaps.e]
  field_simp
  linarith only [sq_nonneg (G.b-G.d)]

theorem shortfall (G : Gaps) :
    1/(1+G.b)-1/(1+G.A) ≤ G.e*G.g*time G/(1+G.b) := by
  have hp := G.Ap
  have hb := G.bp
  have he := G.ep
  have hv := G.vp
  rw [Gaps.g,time]
  field_simp
  linarith only [mul_pos (sub_pos.mpr G.bA) (sub_pos.mpr G.AV)]

theorem saved (G : Gaps) :
    2*(1/(1+G.b)-1/(1+G.A))-(1/(1+G.d)-1/(1+G.b)) ≤ G.e*(G.g*time G)^2 := by
  have h : 2*(G.e*G.g*time G/(1+G.b)) - G.e/(1+G.b)^2 ≤ G.e*(G.g*time G)^2 := by
    have hb := G.bp
    field_simp
    linarith only [mul_nonneg G.ep.le (sq_nonneg ((1+G.b)*(G.g*time G)-1))]
  linarith only [h,delta G,shortfall G]

theorem lower (T : Marked L) (I : Plot L) :
    let G := T.distances I
    2*time G-G.e*(G.g*time G)^2 < front I := by
  let G := T.distances I
  have hs := saved G
  have ha : 1+G.A = L.p-L.τ := by
    change 1+(L.v-L.τ) = _
    linarith only [T.unit]
  have hb : 1+G.b = L.p-I.β := by
    change 1+(L.v-I.β) = _
    linarith only [T.unit]
  have hd : 1+G.d = L.p-L.u := by
    change 1+(L.v-L.u) = _
    linarith only [T.unit]
  rw [ha,hb,hd] at hs
  have hh := front_low I
  rw [T.unit,div_one,← time_at T I] at hh
  change 2*time G-G.e*(G.g*time G)^2 < _
  linarith only [hs,hh]

theorem growth (T : Marked L) (I : Plot L) :
    let G := T.distances I
    (2-G.e)*time G < front I := by
  let G := T.distances I
  have hg : G.g < 1 := by
    have h : G.g + G.σ/G.V + 2*G.w + G.q - G.i < G.ℓ := (T.budget I).price
    linarith only [h,G.l1,G.iq,G.wp,div_pos G.sp G.vp]
  have hh := mul_lt_of_lt_one_left (time_pos G) hg
  have hs := (mul_lt_of_lt_one_right (mul_pos G.gp (time_pos G))
    (hh.trans (time_one G))).trans hh
  apply lt_of_le_of_lt _ (lower T I)
  change (2-G.e)*time G ≤ 2*time G-G.e*(G.g*time G)^2
  linarith only [mul_lt_mul_of_pos_left hs G.ep]

end
end SPR.N9.Late66
