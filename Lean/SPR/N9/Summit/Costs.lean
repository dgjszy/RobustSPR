import SPR.N9.Summit.Physical

/-!
# Keep just one factor at the fourth true upper root in all three readings
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

abbrev tip := L.Y L.W₄

def offer := (L.C₀ - L.U) * (L.U - L.D₀) * L.U * (L.U - L.tip)

def bTest : Prop :=
  L.Y L.b * L.gap L.r * L.gap L.s * L.gap L.h ^ 2 * L.gap L.ρ * L.gap L.π <
  L.gap 0 * L.gap L.c * L.gap L.d * L.b₀ * L.gap L.W₄ * L.gap L.η * L.gap L.B

theorem b_cost : L.bTest := by
  have h := Real.exp_lt_exp.mpr L.first_W
  simp only [two_mul,Real.exp_add] at h
  have he := mul_lt_mul_of_pos_left h (pow_pos L.yb 7)
  rw [bTest,L.gap_eq L.ra.ne' (L.ra.trans L.ab).ne',
    L.gap_eq (L.ab.trans L.bs).ne L.bs.ne,L.gap_eq (L.ab.trans L.bh).ne L.bh.ne,
    L.gap_eq L.aρ.ne L.ρb.ne',L.gap_eq (L.ab.trans L.bπ).ne L.bπ.ne,
    L.gap_eq L.ap.ne' L.bp.ne',L.gap_eq L.ac.ne L.bc.ne,
    L.gap_eq (L.ab.trans L.bd).ne L.bd.ne,L.gap_eq (L.ab.trans L.bW₄).ne L.bW₄.ne,
    L.gap_eq L.aη.ne L.ηb.ne',L.gap_eq (L.ab.trans L.bB).ne L.bB.ne]
  unfold b₀ at *
  linarith only [he]

theorem u_cost :
    (L.U - L.S₀) * (L.U - L.P₀) * (L.U + L.beta) * L.U * (L.U - L.H₀) ^ 2 *
      (L.J - L.U) * L.H.eval L.a <
    (L.U + L.offset) * L.offer * (L.U - L.X₀) * (L.U - 1) * L.H₁.eval L.a := by
  have he := Real.exp_lt_exp.mpr L.early_W
  simp only [two_mul,Real.exp_add,Real.exp_log L.H₀p,Real.exp_log L.H₁p] at he
  have hπ := L.uξ.trans L.ξπ
  have hs := L.uξ.trans L.ξs
  have hr := L.ρη.trans L.ηu
  have hi : L.U * L.gapU L.r * L.gapU L.s * L.gapU L.π * L.gapU L.h ^ 2 *
      L.gapU L.ρ * L.H.eval L.a <
      L.gapU 0 * L.gapU L.c * L.gapU L.d * L.U * L.gapU L.W₄ * L.gapU L.ξ *
        L.gapU L.A * L.H₁.eval L.a := by
    rw [L.gapU_eq L.ra.ne' (L.ra.trans L.au).ne',L.gapU_eq (L.ab.trans L.bs).ne hs.ne,
      L.gapU_eq (L.ab.trans L.bπ).ne hπ.ne,L.gapU_eq L.aH.ne L.uh.ne,
      L.gapU_eq L.aρ.ne hr.ne',L.gapU_eq L.ap.ne' L.early.pos.ne',L.gapU_eq L.ac.ne L.cu.ne',
      L.gapU_eq (L.ab.trans L.bd).ne L.ud.ne,L.gapU_eq (L.ab.trans L.bW₄).ne L.uW.ne,
      L.gapU_eq L.aξ.ne L.uξ.ne,L.gapU_eq L.aA.ne L.uA.ne]
    linarith only [mul_lt_mul_of_pos_left he (pow_pos L.yu 7)]
  rw [L.pastU L.ra,L.upperU hs,L.upperU hπ,L.upperU L.uh,L.lowerU L.aρ hr,
    L.pastU L.ap,L.lowerU L.ac L.cu,L.upperU L.ud,L.upperU L.uW,L.upperU L.uξ,
    L.upperU L.uA,L.unit] at hi
  unfold offer beta offset
  linarith only [hi]

theorem v_cost :
    L.V ^ 3 * L.gapV L.r * L.gapV L.s * L.gapV L.h * L.gapV L.B * L.due * L.H.eval L.a <
    L.gapV 0 * L.gapV L.c * L.gapV L.d * L.V * L.gapV L.W₄ * L.gapV L.ξ * L.gapV L.A *
      L.H₁.eval L.a * L.bill.m := by
  have h := Real.exp_lt_exp.mpr L.late_W
  simp only [Real.exp_add,Real.exp_log L.H₀p,Real.exp_log L.H₁p,
    Real.exp_log L.due_pos,Real.exp_log L.bill.pos] at h
  have hx := L.ξA.trans L.Av
  rw [L.gapV_eq L.ra.ne' (L.ra.trans L.av).ne',L.gapV_eq (L.ab.trans L.bs).ne L.sv.ne',
    L.gapV_eq L.aH.ne L.vh.ne,L.gapV_eq L.aB.ne L.vB.ne,
    L.gapV_eq L.ap.ne' L.late.pos.ne',L.gapV_eq L.ac.ne L.cv.ne',
    L.gapV_eq (L.av.trans L.vd).ne L.vd.ne,L.gapV_eq (L.av.trans L.vW).ne L.vW.ne,
    L.gapV_eq L.aξ.ne hx.ne',L.gapV_eq L.aA.ne L.Av.ne']
  linarith only [mul_lt_mul_of_pos_left h (pow_pos L.yv 7)]

end
end SPR.N9.Bend.Fan
