import SPR.N9.PeakPlace.Paid

/-!
# Reading the four actual lower roots at the first odd root and at j
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

namespace Place
variable (P : Place)

variable (A : P.Roots)
theorem yj : P.y < P.j := P.yh.trans P.hj
theorem ij : A.i < P.j := A.ix.trans (P.xy.trans P.yj)
theorem ηp : 0 < A.η := A.αp.trans A.αη
theorem ηy : A.η < P.y := A.ηi.trans (A.ix.trans P.xy)
theorem ηj : A.η < P.j := P.ηy A |>.trans P.yj
theorem jn : P.j < A.n := P.jl.trans A.ln

theorem weight_pos : 0 < P.weight A :=
  mul_pos A.fp (mul_pos (mul_pos (mul_pos (sub_pos.mpr
    (A.αη.trans (P.ηj A))) (sub_pos.mpr (P.ij A))) (sub_pos.mpr (A.ky.trans P.yj)))
    (sub_pos.mpr (P.jn A)))

theorem front :
    (A.η-A.α)*q P.model.G 1 ≤ (P.j-A.α)*(A.η/P.t) := by
  have hj := P.j_eq
  unfold left at hj
  apply le_of_mul_le_mul_left _ P.tp
  rw [mul_left_comm P.t (A.η-A.α),hj,mul_left_comm P.t,
      mul_div_cancel₀ _ P.tp.ne']
  linarith only [mul_pos A.αp (sub_pos.mpr (P.ηj A))]

theorem middle {v w : ℝ} (hv : v ≤ w) (hw : w ≤ P.y) :
    (v-A.η)*q P.model.G (P.u w) ≤ (P.j-v)*((P.y-A.η)/(P.t-P.y)) := by
  have ht := hw.trans_lt P.yt
  have hj := P.line P.model.Gp ht
  rw [P.j_eq] at hj
  have hq := qp P.model.Gp (P.uu (hw.trans_lt P.yj) P.jt)
  have hp := sub_pos.mpr P.yt
  rw [← mul_div_assoc,le_div_iff₀ hp]
  have h₁ : (P.t-P.y)*q P.model.G (P.u w) ≤ P.j-v := by
    refine (mul_le_mul_of_nonneg_right (sub_le_sub_left hw _) hq.le).trans ?_
    rw [← hj]; linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (P.ηy A).le)
  have h₃ := mul_nonneg (sub_nonneg.mpr (hv.trans hw)) (mul_pos hp hq).le
  linarith only [h₂,h₃]

theorem back : (A.n-A.η)*q P.model.G (-P.model.l) ≤ (A.n-P.j)*(1+P.model.l) := by
  have h := P.line_l P.model.Gp
  rw [P.j_eq] at h
  change (A.n-A.η)*q P.model.G (-P.v P.l) ≤ (A.n-P.j)*(1+P.v P.l)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr P.tl)
  have he : (P.l-P.t)*(1+P.v P.l) = P.l := by
    rw [v,mul_add,mul_div_cancel₀ _ (sub_pos.mpr P.tl).ne']; ring
  rw [mul_left_comm,mul_left_comm (P.l-P.t) (A.n-P.j),he, h.symm]
  linarith only [mul_pos P.jp (sub_pos.mpr A.ln),mul_pos (P.ηp A) (sub_pos.mpr P.jl)]

end Place
end
end SPR.N9.PeakPlace
