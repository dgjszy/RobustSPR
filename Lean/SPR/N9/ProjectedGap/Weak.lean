import SPR.N9.ProjectedGap.Raw

/-!
# A six - contact obstruction using only six weak roots

The final pair enters only through a certified lower bound on its last
distance. The numerator and the box are unchanged throughout.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open SPR.N8 Terminal Terminal.Frame ProjectedGap
variable (C : Layout) {q₀ e : ℝ}

theorem weak_span (hx : C.x - C.z < q₀) (hq : q₀ ≤ C.q - C.z) :
    C.weakReach q₀ * (C.d - C.v) < (C.d - C.z) * (C.x - C.v) :=
  (mul_lt_mul_of_pos_right (C.weak_bounds hx hq).2.2.1
    (sub_pos.mpr C.vd)).trans C.reach_bound.2.2

theorem weak_bill (hx : C.x - C.z < q₀) (hq : q₀ ≤ C.q - C.z) :
    Real.sqrt 3 / 2 * (C.weakReach q₀ * (C.h - C.v) -
      loss (C.d - C.z) (C.s - C.z) (C.h - C.z) (C.weakReach q₀)) <
        C.weakMass * (C.h - C.z) * (C.x - C.z) := by
  obtain ⟨_, _, ht, _, hm⟩ := C.weak_bounds hx hq
  have hh := C.dx.trans (C.xk.trans C.kh)
  have hz := C.zr.trans (C.early_order.1.trans (C.strictCS.trans C.strictSD))
  have hx₀ := hz.trans C.dx
  have hr : loss (C.d - C.z) (C.s - C.z) (C.h - C.z) C.lastReach ≤
      loss (C.d - C.z) (C.s - C.z) (C.h - C.z) (C.weakReach q₀) :=
    ProjectedGap.rebate_mono le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.le _)
      (sub_nonneg.mpr (sub_le_sub_right hh.le _)))
  have ha := mul_lt_mul_of_pos_right ht (sub_pos.mpr (C.vd.trans hh))
  have hb := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hm
    (sub_pos.mpr (hz.trans hh))) (sub_pos.mpr hx₀)
  have hp : 0 < Real.sqrt 3 / 2 := by positivity
  linarith only [C.projected_bill, hb, mul_lt_mul_of_pos_left ha hp,
    mul_le_mul_of_nonneg_left hr hp.le]

/-- The second upper and lower odd roots and the fourth pin are absent. -/
theorem weak_turn (hx : C.x - C.z < q₀) (hq : q₀ ≤ C.q - C.z)
    (he : e < C.v) (hd : C.h - C.s ≤ e - C.weakCap q₀)
    (hb : (C.h - C.s) * (C.s - C.weakCap q₀ + (e - C.weakCap q₀)) ≤ (e - C.weakCap q₀) ^ 2) :
    angle C.r C.s C.c C.v e * (C.weakReach q₀ * (C.h - C.v)) <
      loss (C.d - C.z) (C.s - C.z) (C.h - C.z) (C.weakReach q₀) := by
  obtain ⟨_, hg, ht, hm, _⟩ := C.weak_bounds hx hq
  exact C.guarded_turn (hx.trans hg) ht.le hm he hd hb

end
end SPR.N9.FreePin.Layout
