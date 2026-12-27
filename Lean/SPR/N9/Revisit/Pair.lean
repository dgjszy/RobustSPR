import SPR.N9.Revisit.Windows

/-!
# Free slope tests at the two opening pins
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

open Set Filter Topology

theorem open_pair {t₀ e g l m : ℝ} (hl : C.α < l) (hm : l < m) (ha : m < C.a)
    (hp : min C.r C.ρ ≤ m) (h₁ : 0 < (C.trial t₀ g e).eval l) (h₂ : (C.trial t₀ g e).eval m < 0) :
    Nonempty (C.entry t₀ g e) := by
  have hpina : 0 < (C.trial t₀ g e).eval C.a := by
    have h : Signed true (C.base.eval C.a) := by
      rw [base,taylor_eval,a,sub_add_cancel]
      exact contact C.ok C.threeL
    apply C.kept h
    right
    rw [sheet,taylor_eval,a,sub_add_cancel]
    exact C.threeL.zero _ _ (by decide) (by decide)
  have hx : ∀ᶠ t in 𝓝[>] m, (C.trial t₀ g e).eval t < 0 :=
    ((C.trial t₀ g e).continuous.continuousAt.continuousWithinAt).eventually
      (gt_mem_nhds h₂)
  obtain ⟨t,ht,hm',ha'⟩ := (hx.and (show ∀ᶠ t in 𝓝[>] m, m < t ∧ t < C.a from
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)))).exists
  exact ⟨⟨l,l,t,C.a,C.a,hl,le_rfl,hm.trans hm',ha',le_rfl,C.aξ,
    hp.trans_lt hm',C.max_a,h₁,h₁,ht,hpina,hpina⟩⟩

end Layout

end
end SPR.N9.Relocate
