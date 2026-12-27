import SPR.N9.FreeAnchor.OnChart

/-!
# A lower support valid at all four earlier readings, tight at q
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

theorem speed_pos : 0 < V.speed := by
  have he : V.speed = V.unit * V.C.increment := by
    unfold speed c ξ r s coord FreePin.Layout.increment
    ring
  rw [he]
  exact mul_pos V.up V.C.increment_pos

theorem diff_mono : StrictMono V.diffRoot := by
  intro a b hab
  rw [← sub_pos,V.root_linear]
  exact mul_pos V.speed_pos (sub_pos.mpr hab)

theorem diff_u : 0 < V.diffRoot V.u := by
  rw [u,FreePin.Layout.on_view]
  exact mul_pos (sq_pos_of_pos V.up) V.C.upper_fourth

theorem diff_i : 0 < V.diffRoot V.i :=
  V.diff_u.trans (V.diff_mono V.ui)

theorem diff_neg : V.diffRoot (-V.τ) < 0 := by
  have h : -V.τ < V.α := by linarith only [V.τa]
  exact (V.diff_mono (h.trans (V.αr.trans (V.rc.trans V.cs)))).trans V.negative_s

def offset := -V.α + V.diffRoot 0 * V.modulus V.q
def direction := 1 + V.speed * V.modulus V.q

theorem q_after : V.s < V.q := V.sv.trans V.vq

theorem offset_lt : V.offset ≤ V.τ * V.direction := by
  have he : V.diffRoot 0 - V.τ * V.speed = V.diffRoot (-V.τ) := by
    linarith only [V.root_linear 0 (-V.τ)]
  have hh := mul_neg_of_neg_of_pos (he.trans_lt V.diff_neg) (V.modulus_pos V.q_after)
  unfold offset direction
  linarith only [hh,V.τa]

theorem support_eq (t : ℝ) :
    V.offset + t * V.direction = t - V.α + V.diffRoot t * V.modulus V.q := by
  unfold offset direction
  linear_combination -V.modulus V.q * V.root_linear t 0

theorem lower_gain : V.baseGain * V.offset < V.G * V.τ := by
  by_contra! h
  apply V.no_low
  apply V.line_low V.offset_lt _ _ h
  · rw [V.support_eq,V.curve_eq V.q_after]
  intro t hm
  obtain ⟨_,hq,hs⟩ := V.positive_early hm
  have hv : V.v ≤ t := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact V.v1.le
    · exact (V.v1.trans V.oneY).le
    · exact V.vp'.le
  have hp := V.diff_i.trans (V.diff_mono ((V.iA.trans V.Av).trans_le hv))
  rw [V.support_eq,V.curve_eq hs]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (V.modulus_anti hs hq).le hp.le)

theorem at_even (hi : V.i = 0) : V.baseGain * (-V.α) < V.G * V.τ := by
  refine lt_trans (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ ?_) V.base_pos) V.lower_gain
  exact mul_pos (hi ▸ V.diff_i) (V.modulus_pos V.q_after)

end SPR.N9.FreeRate.View
end
