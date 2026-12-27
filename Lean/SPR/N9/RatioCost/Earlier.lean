import SPR.N9.RatioCost.Actual
import SPR.N9.RatioCost.ActualU

/-!
# Both earlier readings after the same movement
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem movedU :
    (L.U - L.σ) * (L.U + L.beta) * L.U * (L.U - L.H₀) ^ 2 *
      (L.J - L.U) * L.H.eval L.a <
    (L.U + L.offset) * L.offerU * (L.U - 1) * L.H₁.eval L.a := by
  have h : (L.U - L.σ) * (L.U - L.X₀) < (L.U - L.S₀) * (L.U - L.P₀) :=
    L.spread.saving (L.V1.trans L.U1)
  have h₁ := add_pos L.yu (L.offset_pos.trans L.beta_gt)
  have h₂ := pow_pos (sub_pos.mpr L.hpU) 2
  have h₃ := sub_pos.mpr (L.UE.trans L.EJ)
  have ht := mul_lt_mul_of_pos_right h
    (mul_pos (mul_pos (mul_pos (mul_pos h₁ L.yu) h₂) h₃) L.H₀p)
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr L.XU).le
  linarith only [ht,L.fullU]

theorem pastB {x : ℝ} (hx : x < L.a) : L.gap x = L.b₀ - L.Y x := by
  have hn : L.Y x < 0 := div_neg_of_pos_of_neg L.span_pos (sub_neg.mpr hx)
  exact abs_of_pos (sub_pos.mpr (hn.trans L.yb))

theorem lowB {x : ℝ} (ha : L.a < x) (hx : x < L.b) : L.gap x = L.Y x - L.b₀ := by
  rw [gap,abs_sub_comm,abs_of_pos (sub_pos.mpr (L.descending ha hx))]

theorem movedB :
    (L.b₀ - L.σ) * (L.b₀ - L.X₀) * (L.b₀ + L.beta) * L.b₀ * (L.b₀ - L.H₀) ^ 2 *
      (L.J - L.b₀) <
    (L.b₀ + L.offset) * (L.b₀ - L.C₀) * (L.b₀ - L.D₀) * (L.b₀ - L.Z₀) ^ 2 *
      (L.E₀ - L.b₀) * (L.b₀ - L.B₀) := by
  have hi := L.full_cost
  rw [firstTest,L.pastB L.ra,L.upper_gap L.bs,L.upper_gap L.bh,L.lowB L.aρ L.ρb,
    L.upper_gap L.bπ,L.pastB L.ap,L.upper_gap L.bc,L.upper_gap L.bd,L.upper_gap L.bZ,
    L.lowB L.aη L.ηb,L.upper_gap L.bB] at hi
  have h : (L.b₀ - L.σ) * (L.b₀ - L.X₀) < (L.b₀ - L.S₀) * (L.b₀ - L.P₀) :=
    L.spread.saving (L.VX.trans L.Xb)
  have h₁ := add_pos L.yb (L.offset_pos.trans L.beta_gt)
  have h₂ := pow_pos (sub_pos.mpr L.hb) 2
  have h₃ := sub_pos.mpr (L.descending L.aρ L.ρb)
  have ht := mul_lt_mul_of_pos_right h (mul_pos (mul_pos (mul_pos h₁ L.yb) h₂) h₃)
  unfold offset beta at *
  linarith only [hi,ht]

end
end SPR.N9.Bend.Fan
