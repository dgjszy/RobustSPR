import SPR.N9.NearTable.Weights
import SPR.N9.NearTable.Restore

/-!
# Both alternatives of the two-pole comparison at the last contact
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open NearTable

def shareRatio := max (V.shareZ / (V.z + V.shareB * V.m)) ((1 - V.shareA) / V.shareB)

theorem tail_ratio_eq : V.width = (V.q - 1) * V.tailRatio :=
  (mul_div_cancel₀ _ (sub_pos.mpr V.q1).ne').symm

theorem ratio_choice :
    V.shareRatio = V.shareZ / (V.z + V.shareB * V.m) ∨
    V.shareRatio = (1 - V.shareA) / V.shareB := by
  unfold shareRatio
  exact max_choice _ _

/-- Non - strict reverse of the strict bracket inequality. The two endpoints
of the maximum use the same actual upper bound on the last angle. -/
theorem two_nonneg (L : V.Low) :
    V.shareRatio * V.E * V.width * (V.q - 1)+
      V.shareZ * V.m * (V.q - V.n) * V.z * V.δ / (V.atN V.m * V.E) ≤
      V.z * (V.width + V.m) * (V.q - 1 + V.m) := by
  have h := (V.near_input L).result
  have h₁ := h.first
  have h₂ := h.second
  simp only [V.actual_near,clean] at h₁ h₂
  have hz := add_pos V.z_pos (mul_pos V.shareB_pos V.mp)
  have hh := ratios V.total_pos V.costB V.costG (one_pos.trans V.δ1) V.shareB_pos hz
    (C := V.width) (w := V.tailRatio) (n := V.n) (E := V.E)
    V.main_eq V.extra_eq rfl (Z := V.shareZ) rfl V.payF V.payH V.shareB_eq h₁ h₂
    _ V.ratio_choice
  exact restore V.bz V.tail_ratio_eq (sub_add_cancel V.n 1).symm
    (sub_pos.mpr V.q1) V.b_high_pos V.ep' hh

end SPR.N9.FreeRate.View
end
