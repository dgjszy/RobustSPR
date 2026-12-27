import SPR.N9.Twin66.Amplitude

/-!
# An upper bound for the full leading term including the reversed quartic
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Five (Form)
variable {L : Frame} {I : Plot L} {P : Bridge I}

namespace Gaps

def unitFee (G : Gaps) := (1-G.σ)*G.w^2*G.ratio^2/G.i

theorem ratio_pos (G : Gaps) : 0 < G.ratio := div_pos G.bp G.Ap

theorem ratio_lt (G : Gaps) : G.ratio < 1 := (div_lt_one G.Ap).mpr G.bA

theorem splitFee (G : Gaps) :
    G.leading = (1-G.σ)*(G.w*G.ratio)^2 + G.B*G.unitFee := by
  have hi := G.ip
  unfold leading B unitFee
  field_simp
  ring

theorem bulkFee (G : Gaps) : G.leading = G.a*G.q*G.unitFee := by
  have hi := G.ip
  have hq := G.qp
  unfold leading a unitFee
  field_simp

end Gaps

namespace Marked
variable (T : Marked L) (R : Roots P)

theorem partialFee :
    let G := T.distances I
    (1-G.σ)*G.w^2*G.ratio^2*P.k ≤ G.a*κ R*(1+G.V*c₃ R) := by
  dsimp only
  rw [T.pay_identity R]
  let G := T.distances I
  have hb : G.b/(L.v-R.g) ≤ 1 :=
    (div_le_one (sub_pos.mpr (R.gu.trans L.uv))).mpr (sub_le_sub_left R.gb.le _)
  have ho : G.ω/(R.a-L.v) ≤ 1 :=
    (div_le_one (sub_pos.mpr R.va)).mpr (sub_le_sub_right R.oa _)
  have hx := mul_pos G.ap (kpos R)
  have he := mul_pos hx (div_pos L.vpos (sub_pos.mpr (R.fu.trans L.uv)))
  have hu := mul_pos he (div_pos G.bp (sub_pos.mpr (R.gu.trans L.uv)))
  exact (mul_le_of_le_one_right hu.le ho).trans
    ((mul_le_of_le_one_right he.le hb).trans (mul_le_mul_of_nonneg_left (pole_high R) hx.le))

theorem fee :
    let G := T.distances I
    G.unitFee < 2*(1-G.σ)*G.w + G.a*κ R*(1+G.V*c₃ R) := by
  let G := T.distances I
  have h : 1/G.i - 2/G.w < P.k := by
    change 1/(1/(I.W-L.v)) - 2/(1/(L.w-L.v)) < _
    rw [one_div_one_div,div_div_eq_mul_div,div_one]
    exact coefficient_bound P
  have hw := G.wp
  have hp := sub_pos.mpr G.s1
  have hr := G.ratio_pos
  have hk := mul_lt_mul_of_pos_left h (mul_pos (mul_pos hp (pow_pos hw 2)) (pow_pos hr 2))
  have ht := hk.trans_le (T.partialFee R)
  have hs : (1-G.σ)*G.w^2*G.ratio^2*(1/G.i - 2/G.w) =
      G.unitFee-2*(1-G.σ)*G.w*G.ratio^2 := by
    unfold Gaps.unitFee
    have := G.ip
    field_simp
  rw [hs] at ht
  have hb := mul_le_of_le_one_right (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hp) hw).le
    (pow_le_one₀ hr.le G.ratio_lt.le (n := 2))
  dsimp only
  linarith only [ht,hb]

end Marked

end
end SPR.N9.Twin66
