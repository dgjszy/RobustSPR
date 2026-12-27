import SPR.N9.SecPair.Leibniz

/-!
# Linearity, constants, and a single inverse factor
-/
namespace SPR.N9.SecPair
noncomputable section

namespace Span
variable (P : Span)

variable (b : Bool) (F G : Jet) (r : ℝ)

@[simp] theorem dd_const : P.dd b (const r) = 0 := by
  cases b <;> simp [dd,aft,fore,line]
@[simp] theorem dd_one : P.dd b 1 = 0 := by
  cases b <;> simp [dd,aft,fore,line]
@[simp] theorem fore_const : P.fore b (const r) = 0 := by simp [fore,line]
@[simp] theorem fore_one : P.fore b 1 = 0 := by simp [fore,line]

theorem dd_add : P.dd b (F+G) = P.dd b F + P.dd b G := by
  cases b <;> simp [dd,aft,fore,line] <;> ring
theorem dd_sub : P.dd b (F-G) = P.dd b F - P.dd b G := by
  cases b <;> simp [dd,aft,fore,line] <;> ring
theorem dd_scalar : P.dd b (const r * F) = r * P.dd b F := by simp [dd_mul]

theorem fore_drop {r : ℝ} (h : r < P.p) :
    P.fore b (F*(P.shift r)⁻¹) * (P.node b - r) =
      P.fore b F - val (F*(P.shift r)⁻¹) false := by
  have he := P.fore_mul b (F*(P.shift r)⁻¹) (P.shift r)
  rw [mul_assoc,mul_comm _ (P.shift r),P.inverse h,mul_one,P.fore_shift,mul_one,val_shift] at he
  exact eq_sub_of_add_eq' he.symm

theorem dd_drop {r : ℝ} (h : r < P.p) :
    P.dd b (F*(P.shift r)⁻¹) * (P.q - r) =
      P.dd b F - P.fore b (F*(P.shift r)⁻¹) := by
  have he := P.dd_linear b (F*(P.shift r)⁻¹) r
  rw [mul_assoc,mul_comm _ (P.shift r),P.inverse h,mul_one] at he
  exact eq_sub_of_add_eq' he.symm

theorem dd_pole {r : ℝ} (h : r < P.p) :
    P.dd b (P.shift r)⁻¹ = 1 / ((P.p-r)*(P.q-r)*(P.node b-r)) := by
  have he := P.dd_drop b 1 h
  have hf := P.fore_drop b 1 h
  simp only [one_mul,dd_one,fore_one,val_inv,val_shift,low,zero_sub] at he hf
  have hl := sub_pos.mpr h
  have hr := sub_pos.mpr (h.trans P.lt)
  have hm : 0 < P.node b - r := P.away h b
  rw [eq_div_iff hr.ne' |>.mpr he,eq_div_iff hm.ne' |>.mpr hf]
  field_simp

end Span

end
end SPR.N9.SecPair
