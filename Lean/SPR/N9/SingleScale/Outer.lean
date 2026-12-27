import SPR.N9.SingleScale.Layout

/-!
# Transfer of the outer inequalities to one common unit
-/
noncomputable section
namespace SPR.N9.SingleScale

namespace Layout
variable (t : Layout)
def head := (t.h-t.c)/t.h * ((t.h-t.η)/t.h)

/-- Prices involving the last two true odd poles. -/
structure Outer : Prop where
  first : 2*t.r < t.a
  box : t.a*t.b*t.ν < 2*((t.s-t.a)*(t.s-t.b)*(t.ν-t.s))
  charge : t.rise * ((t.b-t.r)/t.b) * ((t.s-t.b)*(1-t.b)/(t.c-t.b)) < t.μ*t.i
  width : (1-t.η)*(t.β-1)*(t.ν-1) < t.δ*(t.δ-t.η)*(t.δ-t.β)*(t.δ-t.ν)
  gap : t.x-t.v < 5*(t.δ-t.x)
  sum : t.J+t.M-1 < t.H
  near : t.Z/(2-t.Z) < t.J
  two : t.head/((1-t.J)*(1-t.M)) * (t.J/t.M-t.φ) * (1-t.φ) < t.φ^2

end Layout

variable (C : Pole44.Chart)

theorem H_eq : (readout C).H = OuterOdds.gap C C.h := factor C _
theorem M_eq : (readout C).M = OuterOdds.gap C C.ν := factor C _
theorem J_eq : (readout C).J = OuterOdds.gap C C.j := factor C _
theorem Z_eq : (readout C).Z = OuterOdds.gap C C.δ := factor C _

theorem pair_eq {t v : ℝ} :
    (rel C t-rel C v)/rel C t = (t-v)/(t-C.τ) := by
  rw [diff, rel, div_div_div_cancel_right₀ (sub_pos.mpr C.τw).ne']

theorem head_eq : (readout C).head = C.headPrice C.h := by
  unfold Layout.head readout
  dsimp only
  rw [pair_eq, pair_eq]
  rfl

theorem rise_eq : (readout C).rise = OuterOdds.increase C := by
  rw [Layout.rise, H_eq]
  change 1 + rel C C.b / (rel C C.x-rel C C.b) * _ = _
  rw [diff, rel, div_div_div_cancel_right₀ (sub_pos.mpr C.τw).ne']
  rfl

theorem mass_eq : (readout C).μ = OuterOdds.mass C := by
  change rel C C.r * rel C C.s / (rel C C.c * rel C C.η) = _
  have hu := sub_pos.mpr C.τw
  unfold rel OuterOdds.mass
  rw [div_mul_div_comm,div_mul_div_comm,div_div_div_cancel_right₀ (mul_pos hu hu).ne']

theorem charge (hs : C.row = 6) :
    let t := readout C
    t.rise * ((t.b-t.r)/t.b) * ((t.s-t.b)*(1-t.b)/(t.c-t.b)) < t.μ*t.i := by
  dsimp only
  rw [rise_eq, mass_eq]
  change _ * ((rel C C.b-rel C C.r)/rel C C.b) *
    ((rel C C.s-rel C C.b)*(1-rel C C.b)/(rel C C.c-rel C C.b)) < _ * rel C C.i
  rw [pair_eq, ← fourth C, diff, diff, diff, rel]
  have hp := sub_pos.mpr C.τw
  have hc := sub_pos.mpr C.bc
  have he : (C.s-C.b)/(C.w-C.τ) * ((C.w-C.b)/(C.w-C.τ)) / ((C.c-C.b)/(C.w-C.τ)) =
      ((C.s-C.b)*(C.w-C.b)/(C.c-C.b))/(C.w-C.τ) := by field_simp
  rw [he, ← mul_div_assoc, ← mul_div_assoc (OuterOdds.mass C)]
  exact (div_lt_div_iff_of_pos_right hp).mpr (OuterOdds.bill C hs)

theorem outer (hs : C.row = 6) : (readout C).Outer := by
  have ht := sub_pos.mpr C.τw
  refine ⟨?_,?_,charge C hs,?_,?_,?_,?_,?_⟩
  · change 2 * rel C C.r < rel C C.a
    rw [rel, rel, ← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right ht).mpr (OuterOdds.early_pair C hs).1
  · change rel C C.a * rel C C.b * rel C C.ν <
      2*((rel C C.s-rel C C.a)*(rel C C.s-rel C C.b)*(rel C C.ν-rel C C.s))
    rw [diff,diff,diff]
    unfold rel
    field_simp
    linarith only [OuterOdds.weak_root C hs]
  · change (1-rel C C.η)*(rel C C.β-1)*(rel C C.ν-1) <
      rel C C.δ*(rel C C.δ-rel C C.η)*(rel C C.δ-rel C C.β)*(rel C C.δ-rel C C.ν)
    conv => lhs; rw [← fourth C, diff, diff, diff]
    rw [diff, diff, diff, rel]
    field_simp
    linarith only [OuterOdds.fourth C]
  · change rel C C.x-rel C C.v < 5*(rel C C.δ-rel C C.x)
    rw [diff, diff, ← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right ht).mpr (OuterOdds.five_gap C)
  · rw [H_eq, M_eq, J_eq]
    exact OuterOdds.outer_sum C
  · rw [Z_eq, J_eq]
    exact OuterOdds.half_gap C
  rw [Layout.φ, H_eq, M_eq, J_eq, head_eq]
  exact OuterOdds.ratio_quadratic C

end SPR.N9.SingleScale
end
