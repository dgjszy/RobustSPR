import SPR.N9.Room115.Price

/-!
# A shared two by two elimination for the two extremal estimates of (497)
-/
namespace SPR.N9.Width115.Axis
noncomputable section

open SPR.N8 Polynomial
variable (D : Axis)

theorem space_identity :
    D.g*(D.divisor*D.opening-(D.γ-D.k)*D.before) =
    D.initial+D.sumGap*D.allowance D.k := by
  rw [D.initial_eq,D.price_eq]
  unfold divisor opening
  ring

theorem product_identity :
    D.g*((D.γ-D.k)*(D.γ-D.i)*(D.δ-D.k)*(D.δ-D.i)-D.divisor*D.prod) =
    (D.γ-D.i+(D.δ-D.k))*D.initial+(D.γ-D.i)*(D.δ-D.i)*D.allowance D.k := by
  rw [D.initial_eq,D.price_eq]
  unfold divisor opening rest before sumGap
  ring

theorem space : (D.γ-D.k)*D.before / D.divisor ≤ D.opening := by
  rw [div_le_iff₀ D.divisor_pos,mul_comm D.opening,← sub_nonneg,←
    mul_nonneg_iff_of_pos_left D.gp,D.space_identity]
  exact add_nonneg D.initial_nonneg (mul_nonneg D.sumGap_pos.le D.price_nonneg)

theorem product :
    D.prod ≤ (D.γ-D.k)*(D.γ-D.i)*(D.δ-D.k)*(D.δ-D.i)/D.divisor := by
  rw [le_div_iff₀ D.divisor_pos,mul_comm D.prod,← sub_nonneg,←
    mul_nonneg_iff_of_pos_left D.gp,D.product_identity]
  have h := sub_pos.mpr D.ig
  have e := sub_pos.mpr (D.kg.trans D.gd)
  exact add_nonneg (mul_nonneg (add_pos h e).le D.initial_nonneg)
    (mul_nonneg (mul_pos h (sub_pos.mpr D.id')).le D.price_nonneg)

end
end SPR.N9.Width115.Axis
