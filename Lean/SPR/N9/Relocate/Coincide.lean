import SPR.N9.Relocate.Near

/-!
# The restored simple zero when the two early nodes coincide
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

open Set Filter Topology

theorem slope_pair {g : ℝ} (f : ℝ → ℝ) (hf : Continuous f) (hp : 0 < f C.z)
    (he : ∀ t, (C.probe g).eval t = (C.z-t)*f t) (hz : C.z = C.ρ) :
    Nonempty (C.gateType g) := by
  have hl : ∀ᶠ t in 𝓝[<] C.z, 0 < f t :=
    hf.continuousAt.continuousWithinAt.eventually (lt_mem_nhds hp)
  have hr : ∀ᶠ t in 𝓝[>] C.z, 0 < f t :=
    hf.continuousAt.continuousWithinAt.eventually (lt_mem_nhds hp)
  obtain ⟨l,h₁,h₂,h₃⟩ := (hl.and (show ∀ᶠ t in 𝓝[<] C.z, t < C.z ∧ C.α < t from
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds C.αz)))).exists
  obtain ⟨m,h₄,h₅,h₆⟩ := (hr.and (show ∀ᶠ t in 𝓝[>] C.z, C.z < t ∧ t < C.a from
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (C.zr.trans C.ra))))).exists
  refine C.from_pair h₃ (h₂.trans h₅) h₆
    ((min_le_right _ _).trans (hz ▸ h₅.le)) ?_ ?_
  · rw [he]
    exact mul_pos (sub_pos.mpr h₂) h₁
  rw [he]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr h₅) h₄

def residue (D : Cut C.η C.O C.v C.y C.z) (t : ℝ) :=
  C.strip.eval t * D.line t * (C.sheet false true).eval t -
    (C.H false).eval t * (C.lead true true * ((t-C.π)*(t-C.γ)*(t-C.δ))) *
      (C.sheet true false).eval t

theorem coincident (hz : C.z = C.ρ) (D : Cut C.η C.O C.v C.y C.z) :
    Nonempty (C.gateType D.g) := by
  apply C.slope_pair (C.residue D) _ _ _ hz
  · unfold residue Cut.line
    fun_prop
  · have he : (C.sheet true false).eval C.z = 0 := by
      rw [sheet,taylor_eval,z,sub_add_cancel]
      exact C.one.zero _ _ (by decide) (by decide)
    have hb := C.old_z
    rw [C.base_read,C.second_z,add_zero,mul_right_comm] at hb
    have hv := C.zη.trans C.ηv
    have ho := hv.trans (C.vy.trans C.yO)
    rw [residue,he,mul_zero,sub_zero,mul_right_comm]
    exact mul_pos (pos_of_mul_pos_left hb
      (mul_pos_of_neg_of_neg (sub_neg.mpr C.zη) (sub_neg.mpr ho)).le)
      (D.value C.zpos hv C.vy C.yO C.zpos.le ho)
  intro t
  rw [C.probe_read,D.factor,second,C.Fplus,residue,← hz]
  ring

end Layout

end
end SPR.N9.Relocate
