import SPR.N9.PeakPlace.Roots

/-!
# A cubic AM-GM bound for the constant width
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

namespace Place
variable (P : Place)

variable (A : P.Roots)

theorem amgm :
    (A.η/P.t)*((P.y-A.η)/(P.t-P.y))^2 ≤ P.model.small := by
  have hp := P.tp
  have hy := sub_pos.mpr P.yt
  have hx := P.ηp A
  have h1 : 27*A.η*(P.y-A.η)^2 ≤ 4*P.y^3 := by
    have hz : 0 ≤ 4*P.y-3*A.η := by linarith [P.ηy A]
    linarith only [mul_nonneg hz (sq_nonneg (P.y-3*A.η))]
  change _ ≤ 4*(P.u P.y-1)^3/(27*P.u P.y)
  unfold u
  field_simp
  linarith only [h1]

def frac := P.E 0/P.weight A

theorem constant :
    P.R 0 ≤ P.target A*P.frac A := by
  have := P.weight_pos A
  have := P.sp
  simp only [R,Box.even,Fin.val_zero,pow_zero,mul_one,target,frac]
  exact le_of_eq (by field_simp)

theorem price :
    P.frac A * (q P.model.G P.model.a*q P.model.G P.model.B*
      q P.model.G (-P.model.l)*q P.model.G 1) ≤ P.model.small*(1+P.model.l) := by
  let b := (P.y-A.η)/(P.t-P.y)
  have hb : 0 < b := div_pos (sub_pos.mpr (P.ηy A)) (sub_pos.mpr P.yt)
  have h1 := P.front A
  have h2 : (A.i-A.η)*q P.model.G P.model.B ≤ (P.j-A.i)*b :=
    P.middle A A.ix.le P.xy.le
  have h3 : (A.k-A.η)*q P.model.G P.model.a ≤ (P.j-A.k)*b :=
    P.middle A A.ky.le le_rfl
  have h4 := P.back A
  have l1 := mul_pos (sub_pos.mpr A.αη) P.model.q1
  have l2 := mul_pos (sub_pos.mpr A.ηi) P.model.qB
  have l3 := mul_pos (sub_pos.mpr (A.ηi.trans (A.ix.trans A.xk))) P.model.qA
  have l4 := mul_pos (sub_pos.mpr ((P.ηj A).trans (P.jn A))) P.model.qL
  have h12 := mul_le_mul h1 h2 l2.le (l1.le.trans h1)
  have h34 := mul_le_mul h3 h4 l4.le (l3.le.trans h3)
  have hv := mul_le_mul h12 h34 (mul_pos l3 l4).le ((mul_pos l1 l2).le.trans h12)
  have hf := mul_le_mul_of_nonneg_right A.fee (mul_pos (mul_pos (mul_pos P.model.qA
    P.model.qB) P.model.qL) P.model.q1).le
  rw [frac,div_mul_eq_mul_div,div_le_iff₀ (P.weight_pos A)]
  refine le_trans hf (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (P.amgm A) (add_pos one_pos P.model.lp).le)
    (P.weight_pos A).le))
  unfold b at hv
  unfold weight
  linarith only [mul_le_mul_of_nonneg_left hv A.fp.le]

end Place
end
end SPR.N9.PeakPlace
