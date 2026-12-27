import SPR.N9.FreeGap.Map

/-!
# Cancellation at the true terminal root
-/

noncomputable section
namespace SPR.N9.FreeGap

namespace Map
variable (F : Map)

theorem cut_eq : (1 - F.a) * F.H * F.B.cut F.κ = F.b * F.r * F.axis := by
  apply mul_left_cancel₀ F.cp.ne'
  rw [show F.C * ((1 - F.a) * F.H * F.B.cut F.κ) =
       F.C * (1 - F.a) * F.H * F.B.cut F.κ by ring,← F.span]
  unfold Data.cut
  have hp := F.B.margin
  field_simp
  rw [← F.axis_eq]
  have h : F.H * F.B.g = F.C * F.b * F.r := by rw [mul_comm,F.root,F.bz]
  linear_combination F.a * (1 + F.κ * F.B.L) * h

theorem cut_balance (R : ℝ) :
    R * F.H * (1 - F.B.cut F.κ) = F.T * R - F.rate * F.pay R := by
  have ha := sub_pos.mpr F.a1
  rw [pay,← mul_div_assoc]
  have h : (1 - F.a) * (F.H - F.T) + F.rate * F.r * F.a = F.b * F.r * F.axis := by
    unfold T rate axis
    linear_combination F.κ * F.r * F.bz
  field_simp
  linear_combination R * h - R * F.cut_eq

theorem y_eq : F.H * F.B.j * F.B.g * F.C = F.B.E * F.y * F.r := by
  linear_combination F.B.j * F.C * F.root + F.r * F.price

theorem n_pos : 0 < F.N := by
  have h : 0 < F.B.E + F.B.L := add_pos F.ep F.B.lp
  have hp := mul_pos F.B.sp (add_pos F.B.lp F.B.gp)
  rw [F.B.right] at hp
  rw [← F.mass]
  exact mul_pos F.hp (pos_of_mul_pos_right hp h.le)

theorem axis_pos : 0 < F.axis := by
  rw [← F.axis_eq]
  exact mul_pos F.ap (add_pos_of_pos_of_nonneg one_pos (mul_nonneg F.kp F.B.lp.le))

theorem c_pos : 0 < F.C + F.m * F.a := by
  rw [← F.sum]
  exact mul_pos F.ap (add_pos F.ep F.B.lp)

theorem rate_pos : 0 < F.rate :=
  add_pos_of_pos_of_nonneg F.bp
    (mul_nonneg (mul_nonneg F.zp.le F.kp) (sub_nonneg.mpr F.b1.le))

theorem y_pos : 0 < F.y :=
  pos_of_mul_pos_right ((mul_pos (mul_pos F.B.jp F.zp) F.cp).trans_eq F.price) F.ep.le

end Map

end SPR.N9.FreeGap
end
