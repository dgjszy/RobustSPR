import SPR.N9.RatioCost.Gaps

/-!
# Keep the two negative poles and the actual first positive root
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

abbrev J := L.Y L.ρ
theorem EJ : L.E₀ < L.J := L.descending L.aρ L.ρη

theorem chargedU :
    L.stepU L.r + L.stepU L.s + L.stepU L.π + 2 * L.stepU L.h + L.stepU L.ρ +
      Real.log (L.H.eval L.a) <
    L.stepU 0 + L.stepU L.c + L.stepU L.d + 2 * L.stepU L.Z + L.stepU L.ξ + L.stepU L.A +
      Real.log (L.H₁.eval L.a) := by
  have cap (x : ℝ) (hx : L.u < x) (hz : x ≤ L.Z) : L.stepU x ≤ L.stepU L.Z := by
    rcases hz.eq_or_lt with rfl|h
    · exact le_rfl
    exact (step_right L.au hx h).le
  have hw := L.uN.trans L.NW
  linarith only [L.balanceU,cap _ (L.uh.trans (L.hj.trans (L.jl.trans L.lz))) (le_max_left _ _),
    cap _ hw (L.Wo.le.trans (le_max_right _ _)),step_right L.au L.uh L.hγ,
    step_right L.au (L.uh.trans L.hj) L.jl,step_right L.au L.uN L.Nδ]

theorem pastU {x : ℝ} (hx : x < L.a) : L.gapU x = L.U - L.Y x := by
  have hn : L.Y x < 0 := div_neg_of_pos_of_neg L.span_pos (sub_neg.mpr hx)
  exact abs_of_pos (sub_pos.mpr (hn.trans L.yu))

theorem fullU :
    (L.U - L.S₀) * (L.U - L.P₀) * (L.U + L.beta) * L.U * (L.U - L.H₀) ^ 2 *
      (L.J - L.U) * L.H.eval L.a <
    (L.U + L.offset) * L.offerU * (L.U - L.X₀) * (L.U - 1) * L.H₁.eval L.a := by
  have he := Real.exp_lt_exp.mpr L.chargedU
  simp only [two_mul,Real.exp_add,Real.exp_log L.H₀p,Real.exp_log L.H₁p] at he
  have hπ := L.uξ.trans L.ξπ
  have hs := L.uξ.trans L.ξs
  have hr := L.ρη.trans L.ηu
  have hi : L.U * L.gapU L.r * L.gapU L.s * L.gapU L.π * L.gapU L.h ^ 2 *
      L.gapU L.ρ * L.H.eval L.a <
      L.gapU 0 * L.gapU L.c * L.gapU L.d * L.gapU L.Z ^ 2 * L.gapU L.ξ *
        L.gapU L.A * L.H₁.eval L.a := by
    rw [L.gapU_eq L.ra.ne' (L.ra.trans L.au).ne',L.gapU_eq (L.ab.trans L.bs).ne hs.ne,
      L.gapU_eq (L.ab.trans L.bπ).ne hπ.ne,L.gapU_eq L.aH.ne L.uh.ne,
      L.gapU_eq L.aρ.ne hr.ne',L.gapU_eq L.ap.ne' L.early.pos.ne',L.gapU_eq L.ac.ne L.cu.ne',
      L.gapU_eq (L.ab.trans L.bd).ne L.ud.ne,L.gapU_eq (L.ab.trans L.bZ).ne L.uZ.ne,
      L.gapU_eq L.aξ.ne L.uξ.ne,L.gapU_eq L.aA.ne L.uA.ne]
    linarith only [mul_lt_mul_of_pos_left he (pow_pos L.yu 7)]
  rw [L.pastU L.ra,L.upperU hs,L.upperU hπ,L.upperU L.uh,L.lowerU L.aρ hr,
    L.pastU L.ap,L.lowerU L.ac L.cu,L.upperU L.ud,L.upperU L.uZ,L.upperU L.uξ,
    L.upperU L.uA,L.unit] at hi
  unfold offerU beta offset
  linarith only [hi]

end
end SPR.N9.Bend.Fan
