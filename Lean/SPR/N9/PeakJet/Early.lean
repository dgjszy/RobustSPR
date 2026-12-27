import SPR.N9.PeakJet.Budget

/-!
# Projecting the true lower-even value to the same constant mass
-/
namespace SPR.N9.PeakJet
noncomputable section

open PeakCone SPR.N8.TailPeak

namespace Model
variable (M : Model)

theorem Gp : 0 < M.G := zero_lt_one.trans (M.p1.trans M.GP)
theorem q1 : 0 < q M.G 1 := qp M.Gp (M.p1.trans M.GP)
theorem qA : 0 < q M.G M.a := qp M.Gp (M.pA.trans M.GP)
theorem qB : 0 < q M.G M.B := qp M.Gp (M.BA.trans (M.pA.trans M.GP))
theorem qL : 0 < q M.G (-M.l) := qp M.Gp ((neg_neg_of_pos M.lp).trans M.Gp)

def small := 4*(M.a-1)^3/(27*M.a)
theorem sp : 0 < M.small :=
  div_pos (mul_pos (by norm_num) (pow_pos (sub_pos.mpr M.a1) _)) (mul_pos (by norm_num) M.ap)

theorem limit_ratio
    (hc : (M.G-M.p)*(M.G+M.l)^2 > (M.G-1)^3) :
    q M.G 1^3 ≤ q M.G M.p*q M.G (-M.l)^2 := by
  have := M.Gp
  unfold q
  field_simp
  linarith only [hc]

theorem first_bound {r b d : ℝ} (h : b*M.sheets M.G ≤ M.cap M.G)
    (hd : 0 ≤ d) (hr : r ≤ b*d)
    (hf : d*(q M.G M.a*q M.G M.B*q M.G (-M.l)*q M.G 1) ≤ M.small*(1+M.l))
    (hc : (M.G-M.p)*(M.G+M.l)^2 > (M.G-1)^3) (hl : M.l ≤ 10) :
    r ≤ M.ceiling := by
  have hg := M.left M.GP h
  have ha := M.qA
  have hb := M.qB
  have hp := M.q1
  have hh := M.qL
  have ht := qm M.Gp M.BA.le
  have hz : b*(q M.G M.p*q M.G (-M.l)) ≤ q M.G 1^4*(q M.G M.a*q M.G M.B) := by
    rw [sq (q M.G M.a)] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht ha.le)
      (by positivity))
  have hp' := qp M.Gp (show M.p < M.G from M.GP)
  have hv : M.small*(1+M.l) ≤ M.ceiling := by
    refine (mul_le_mul_of_nonneg_left (by linarith : 1+M.l ≤ 11) M.sp.le).trans ?_
    unfold small Params.ceiling
    exact le_of_eq (by ring)
  have hw := (hf.trans hv)
  have hi := mul_le_mul_of_nonneg_right (M.limit_ratio hc) M.ceiling_pos.le
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos hp' hh) hh)
  refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hz (mul_nonneg hd hh.le),
    mul_le_mul_of_nonneg_left hw (pow_nonneg hp.le 3), hi]

end Model
end
end SPR.N9.PeakJet
