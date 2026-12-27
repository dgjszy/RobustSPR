import SPR.N9.Revisit.Pair

/-!
# A simple crossing even when the contact coincides with the first upper root
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

open Set Filter Topology

theorem open_slope {g e : ℝ} (f : ℝ → ℝ) (hf : Continuous f) (hp : 0 < f C.z)
    (he : ∀ t, (C.trial C.z g e).eval t = (C.z - t) * f t) (hz : C.z = C.ρ) :
    Nonempty (C.entry C.z g e) := by
  have hl : ∀ᶠ t in 𝓝[<] C.z, 0 < f t :=
    hf.continuousAt.continuousWithinAt.eventually (lt_mem_nhds hp)
  have hr : ∀ᶠ t in 𝓝[>] C.z, 0 < f t :=
    hf.continuousAt.continuousWithinAt.eventually (lt_mem_nhds hp)
  obtain ⟨l,h₁,h₂,h₃⟩ := (hl.and (show ∀ᶠ t in 𝓝[<] C.z, t < C.z ∧ C.α < t from
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds C.αz)))).exists
  obtain ⟨m,h₄,h₅,h₆⟩ := (hr.and (show ∀ᶠ t in 𝓝[>] C.z, C.z < t ∧ t < C.a from
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (C.zr.trans C.ra))))).exists
  refine C.open_pair h₃ (h₂.trans h₅) h₆
    ((min_le_right _ _).trans (hz ▸ h₅.le)) ?_ ?_
  · rw [he]
    exact mul_pos (sub_pos.mpr h₂) h₁
  rw [he]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr h₅) h₄

def coreValue (g e t : ℝ) :=
  C.strip.eval t * (g*t+e) * (C.sheet false true).eval t -
    (C.H false).eval t * (C.lead true true * ((t-C.π)*(t-C.γ)*(t-C.δ))) *
      (C.sheet true false).eval t

theorem open_same (hz : C.z = C.ρ) {g e : ℝ} (hg : 0 < g) (hp : 0 < e) :
    Nonempty (C.entry C.z g e) := by
  apply C.open_slope (C.coreValue g e) _ _ _ hz
  · unfold coreValue
    fun_prop
  · have he : (C.sheet true false).eval C.z = 0 := by
      rw [sheet,taylor_eval,z,sub_add_cancel]
      exact C.one.zero _ _ (by decide) (by decide)
    have hb := C.old_z
    rw [C.base_read,C.second_z,add_zero,mul_right_comm] at hb
    have hv := C.zη.trans C.ηv
    have ho := hv.trans (C.vy.trans C.yO)
    rw [coreValue,he,mul_zero,sub_zero,mul_right_comm]
    exact mul_pos (pos_of_mul_pos_left hb
      (mul_pos_of_neg_of_neg (sub_neg.mpr C.zη) (sub_neg.mpr ho)).le)
      (add_pos (mul_pos hg C.zpos) hp)
  intro t
  rw [C.trial_read,second,C.Fplus,coreValue,← hz]
  ring

end Layout

end
end SPR.N9.Relocate
