import SPR.N8.Intersection.Loss

/-!
# Transfer to the auxiliary intersection
-/

namespace SPR.N8.Intersection

noncomputable section

namespace Model

variable (M : Model)

/-- Normalized data from the two physical poles at distance d. -/
structure Reading (d r : ℝ) : Prop where
  dp : 0 < d
  dz : d < M.Z
  rp : 0 < r
  rv : r < M.V
  x : M.rx d ≤ r
  hi : M.W < M.intercept d r
  hc : M.C < M.cost d r

variable {d r : ℝ}

theorem balancePrice (hd : 0 < d) :
    M.intercept d (M.rn d) - M.cost d (M.rn d) = M.W - M.C := by
  rw [intercept, cost, ← M.balance hd]
  ring

/-- Along the n-bound, both masses rise by the same amount as d falls. -/
theorem priceN (hd : 0 < d) (hz : d < M.Z) (he : M.g ≤ d) (hb : M.b < M.a d) :
    M.intercept d (M.rn d) ≤ M.intercept M.g (M.rn M.g) := by
  have hL : M.left d (M.rn d) ≤ M.left M.g (M.rn M.g) := by
    rw [M.massLeft hd, M.massLeft M.gp]
    have hp := add_pos M.vp (mul_pos M.νp M.lp)
    have ht := sub_pos.mpr (M.gz.trans M.ze)
    have hl := M.lp
    have hg := M.gp
    gcongr
  have h₁ := mul_le_mul_of_nonneg_right hL (sub_pos.mpr hb).le
  have h₂ := mul_le_mul_of_nonneg_left (M.aAnti M.gp he hz)
    (M.leftPos M.gp M.gz (M.rnPos M.gp)).le
  have h₃ := M.balance hd
  have h₄ := M.balance M.gp
  unfold intercept
  linear_combination h₁ + h₂ + (1 - M.b) * h₃ - (1 - M.b) * h₄

variable {M} (H : M.Reading d r)

include H

theorem Reading.factors : M.b < M.a d := by
  have hs := div_pos (mul_pos (add_pos M.ep M.lp) (sub_pos.mpr H.rv)) M.lp
  have hi := mul_pos (M.ap H.dp H.dz) (M.wp.trans H.hi)
  have hc := mul_pos (sub_pos.mpr (M.aOne H.dp)) (M.cp.trans H.hc)
  apply lt_of_mul_lt_mul_left _ (show 0 < M.right r from hs).le
  unfold intercept at hi
  unfold cost at hc
  linarith only [hi, hc]

theorem Reading.bOne : M.b < 1 := H.factors.trans (M.aOne H.dp)

/-- If r is too small for the intercept comparison then the cost comparison
works. No intermediate choice of r giving equality is required. -/
theorem Reading.atN : M.W < M.intercept d (M.rn d) := by
  rcases le_total (M.rn d) r with he | he
  · exact H.hi.trans_le (M.interceptAnti H.dp H.dz H.bOne he)
  · have h := H.hc.trans_le (M.costMono H.dp H.dz he)
    linarith only [h, M.balancePrice H.dp]

theorem Reading.transfer : M.W < M.intercept M.g (M.rn M.g) := by
  rcases le_total M.g d with he | he
  · exact H.atN.trans_le (M.priceN H.dp H.dz he H.factors)
  · rw [M.meet]
    have h := H.hi.trans_le (M.interceptAnti H.dp H.dz H.bOne H.x)
    exact h.trans_le (M.priceX H.dp he M.gz H.bOne)

theorem Reading.masses :
    0 < M.R ∧ 0 < M.S ∧ M.C < M.R * M.a M.g - M.S * M.b := by
  have hi := H.transfer
  have hc : M.C < M.cost M.g (M.rn M.g) := by
    linarith only [hi, M.balancePrice M.gp]
  have hp := M.leftPos M.gp M.gz (M.rnPos M.gp)
  have hs : 0 < M.right (M.rn M.g) := by
    unfold intercept at hi
    have h := sub_pos.mp (M.wp.trans hi)
    exact pos_of_mul_pos_left ((mul_pos hp (sub_pos.mpr (M.aOne M.gp))).trans h)
      (sub_pos.mpr H.bOne).le
  unfold cost at hc
  rw [M.massLeft M.gp] at hp hc
  rw [M.massRight M.gp] at hs hc
  exact ⟨hp, hs, hc⟩

end Model
end
end SPR.N8.Intersection
