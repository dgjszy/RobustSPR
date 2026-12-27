import Mathlib.Tactic

/-!
# Late reciprocal ratio at the actual weak root
-/
namespace SPR.N9.VContact
noncomputable section

theorem late {D V y x : ℝ} (hd : 0 < D) (hv : D < V)
    (h₁ : V < 1) (hy : 0 < y) (h : y < x) (hx : x < 1) :
    1 + D * (x - y) / (1 - D * x) <
      (1 / y - V) / (1 / x - V) * (y / x) := by
  have hp := hy.trans h
  have hu := (hd.trans hv)
  have ht := sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_right h₁.le hp.le hx)
  have he := sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_right (hv.trans h₁).le hp.le hx)
  have e : (1 / y - V) / (1 / x - V) * (y / x) = (1 - V * y) / (1 - V * x) := by
    rw [show 1 / y - V = (1 - V * y) / y by field_simp,
      show 1 / x - V = (1 - V * x) / x by field_simp]
    field_simp
  rw [e,show 1 + D * (x - y) / (1 - D * x) =
    (1 - D * x + D * (x - y)) / (1 - D * x) by rw [add_div,div_self he.ne'],
    div_lt_div_iff₀ he ht]
  linarith only [mul_pos (sub_pos.mpr hv) (sub_pos.mpr h)]

end
end SPR.N9.VContact
