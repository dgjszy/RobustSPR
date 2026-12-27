import SPR.N8.Infinity.ReadTests

/-!
# Strict signs of the fixed and adaptive probes

Every strict sign comes from a price inequality on the actual windows
or from a coefficient of the same pair of physical spectra.
-/

namespace SPR.N8.Infinity.Tests

open Set

noncomputable section

variable (M : Model) (neg : Bool)

theorem fixed_left : Fails M.chart neg .J := by
  have ht : (1:ℝ)/2 ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num
  have h := M.left_den (by norm_num : (1:ℝ) < 2) (M.relax ht (M.price_large ht le_rfl))
  simpa [Fails,group,left,sub_neg] using h

theorem fixed_pair : Fails M.chart neg .M := by
  have ht : (1:ℝ)/4 ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num
  simp only [Fails,group,pair,left]
  rcases M.price_choice ht with h | h
  · left
    simpa [sub_neg] using M.left_den (by norm_num : (1:ℝ) < 4) (M.relax ht h)
  · right
    simpa [sub_neg] using M.left_den (by norm_num : (1:ℝ) < 4) (M.relax ht h)

theorem probe_eight : Fails M.chart neg .I := by
  simpa [Fails,group,right,sub_neg] using M.right_den (by norm_num : (1:ℝ) < 8)

theorem probe_four : Fails M.chart neg .U := by
  simpa [Fails,group,right,sub_neg] using M.right_den (by norm_num : (1:ℝ) < 4)

theorem nonnegative_D (hn : 0 ≤ M.n) : Fails M.chart false .D := by
  simp only [Fails,group,linear,Bool.false_eq_true,↓reduceIte,pair]
  simpa [cost,price,sub_neg,Chart.limit] using M.positive_linear hn

theorem nonpositive_D (hn : M.n ≤ 0) : Fails M.chart true .D := by
  simp only [Fails,group,linear,↓reduceIte,pair]
  simpa [cost,price,sub_neg,Chart.limit] using M.negative_linear hn

theorem nonnegative_C (hn : 0 ≤ M.n) : Fails M.chart false .C := by
  have h := M.third_test (e := 1) le_rfl (by simpa using hn)
  simpa [Fails,group,cubic,sub_neg] using h

theorem nonpositive_C : Fails M.chart true .C := by
  have h := M.third_test (e := 2) (by norm_num) (by linarith only [M.n_lower])
  simpa [Fails,group,cubic,sub_neg] using h

theorem nonpositive_L (hn : M.n ≤ 0) : Fails M.chart true .L := by
  simp only [Fails,group,adaptive,↓reduceIte,pair]
  simpa [moving,gain,m,sub_neg] using M.negative_test hn

theorem nonnegative_L : Fails M.chart false .L := by
  let c := M.chart
  have hm : 1 < 2-c.α := by linarith only [c.α_lt]
  have hv := sub_pos.mpr (c.contact_lt.trans hm)
  have hu := M.u_contact
  have hk := c.k_pos
  have hj := c.J_pos
  simp only [Fails,group,adaptive,Bool.false_eq_true,↓reduceIte,one,moving,gain,m,
    sub_eq,mul_eq,add_eq,pow_eq,read_one,read_two,read_four,k_eq,a_eq,w_eq,u_eq,j_eq,sub_neg]
  apply M.moving_test.trans_le
  gcongr

end
end SPR.N8.Infinity.Tests
