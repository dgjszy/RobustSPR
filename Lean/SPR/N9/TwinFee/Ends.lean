import SPR.N9.TwinFee.Toll

/-!
# Eliminate one continuous root without subdividing its interval
-/
namespace SPR.N9.TwinFee
noncomputable section

def atRoot (t b F K J a : ℝ) := toll (a - t) (F / a - b) K J (b - t)

variable {a c t b F K J : ℝ}

theorem change (ha : 0 < a) (hc : 0 < c) (ht : t < b) :
    atRoot t b F K J a - atRoot t b F K J c =
      (K - t * ((J - K) / (b - t))) * ((a + F / a) - (c + F / c)) := by
  unfold atRoot toll
  have h := sub_pos.mpr ht
  field_simp
  ring

theorem decline (ha : 0 < a) (hac : a ≤ c) (hcb : c ≤ b) (hf : b^2 ≤ F) :
    c + F / c ≤ a + F / a := by
  have hc := ha.trans_le hac
  have hub : a * c ≤ F :=
    (mul_le_mul (hac.trans hcb) hcb hc.le (hc.trans_le hcb).le).trans
      (by simpa [sq] using hf)
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hub)]

/-- Real endpoints are allowed. The endpoint b is only used in this
fee, which has no pole at B = 0. -/
theorem ends (ht : t < b) (hc : 0 < c) (hca : c ≤ a) (hab : a ≤ b)
    (hf : b^2 ≤ F) :
    min (atRoot t b F K J c) (atRoot t b F K J b) ≤ atRoot t b F K J a := by
  have ha := hc.trans_le hca
  have hb := ha.trans_le hab
  rcases le_total (K - t * ((J - K) / (b - t))) 0 with hk | hk
  · refine min_le_of_left_le (sub_nonneg.mp ?_)
    rw [change ha hc ht]
    exact mul_nonneg_of_nonpos_of_nonpos hk
      (sub_nonpos.mpr (decline hc hca hab hf))
  refine min_le_of_right_le (sub_nonneg.mp ?_)
  rw [change ha hb ht]
  exact mul_nonneg hk (sub_nonneg.mpr (decline ha hab le_rfl hf))

end
end SPR.N9.TwinFee
