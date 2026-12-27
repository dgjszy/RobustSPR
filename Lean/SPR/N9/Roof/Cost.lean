import SPR.N9.Prism.Fee
import SPR.N9.Roof.Descend

/-!
# The two actual charges without normalizing the edge amplitude
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Prism

noncomputable section

variable (L : Layout 5)


open Gain
open SPR.N8.Horizontal (even upper)

theorem pay_ascends : L.pay L.c < L.pay L.d := by
  apply lt_of_mul_lt_mul_left _ (L.line_pos L.cp).le
  exact (mul_lt_mul_of_pos_right L.lines L.pay_c).trans L.pay_lines

theorem last_cost : L.ζ - L.c < L.cost L.c :=
  (reserve L.cd L.dh L.hx L.xγ L.γy L.yl L.yζ (α := L.pay L.c) (β := L.pay L.d)
    rfl rfl L.pay_c L.pay_ascends).trans L.price_gain

theorem first_fee {F : SPR.N8.Horizontal.Frame} (p : SPR.N8.Horizontal.Projection L.geometry F) :
    (1 - F.A) * (1 - F.B) * (1 + 3 * (F.s / F.f)) < F.price := by
  have he : L.geometry.first = L.cost L.c := L.explicit_cost.symm
  have h := p.first_fee
  rw [he] at h
  have hw := sub_pos.mpr L.cx₅
  have hd := sub_pos.mpr L.dx
  have hx := Real.sqrt_le_sqrt (show (L.x-L.d)^2 ≤ (L.x-L.c)*(L.x-L.d) by
    rw [sq]; exact mul_le_mul_of_nonneg_right (sub_le_sub_left L.cd.le _) hd.le)
  rw [Real.sqrt_sq hd.le] at hx
  have ht : 1 + 3*(F.s/F.f) < L.cost L.c / (L.x-L.c) := by
    have hh := L.gain
    rw [add_sq,Real.sq_sqrt (mul_pos hw hd).le] at hh
    rw [p.fraction]
    change 1+3*((L.x-L.d)/(L.x-L.c)) < _
    field_simp
    apply lt_of_mul_lt_mul_right _ hw.le
    linarith only [hh,mul_le_mul_of_nonneg_left hx hw.le]
  have hp := mul_pos (sub_pos.mpr F.At) (sub_pos.mpr F.Bt)
  refine (mul_lt_mul_of_pos_left ht hp).trans ?_
  rw [← mul_div_assoc,div_lt_iff₀ hw]
  exact h

theorem weak_value (t : ℝ) :
    L.X₀.eval t = (L.D.P false).coeff 4 * even L.geometry t := by
  rw [X₀,L.valid.weak_eval]
  change _ * ((t-L.r)*(t-L.s)*(t-L.h)*(t-L.l)) =
    _ * ((L.r-t)*(L.s-t)*(L.h-t)*(L.l-t))
  ring

theorem edge_value (t : ℝ) :
    L.F.eval t = L.F.coeff 4 * upper L.geometry t := by
  rw [F,L.valid.edge_eval]
  change _ * ((t-L.α)*(t-L.β)*(t-L.γ)*(t-L.ζ)) =
    _ * ((L.α-t)*(L.β-t)*(L.γ-t)*(L.ζ-t))
  ring

theorem physical {t : ℝ} (ht : (L.D.P true).eval t = 0) :
    L.R.eval t = L.A * even L.geometry t * upper L.geometry t := by
  rw [L.cross false ht,L.weak_value,L.edge_value,A]
  ac_rfl

theorem lower_sheet (v : Bool) (t : ℝ) (ht : 0 < t) :
    (L.D.P false).coeff 4 * even L.geometry t * L.E.eval t ≤ (L.D.Q true v).eval t := by
  rw [← L.weak_value]
  have he := (L.valid.sheet false v).nonneg t ht.le
  simp only [X₀,E,Data.Q,Data.W,eval_add,eval_mul,eval_sub] at he ⊢
  linarith only [he]

end
end SPR.N9.Crown.Layout


