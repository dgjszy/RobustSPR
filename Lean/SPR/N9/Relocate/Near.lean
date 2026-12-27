import SPR.N9.Relocate.Marks

/-!
# Strictly open neighborhoods, including coincident centers
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

open Set Filter Topology

theorem max_a : max C.r C.ρ < C.a := max_lt C.ra (C.ρc.trans C.ca)

theorem from_pair {g l m : ℝ} (hl : C.α < l) (hm : l < m) (ha : m < C.a)
    (hp : min C.r C.ρ ≤ m) (h₁ : 0 < (C.probe g).eval l) (h₂ : (C.probe g).eval m < 0) :
    Nonempty (C.gateType g) := by
  have hx : ∀ᶠ t in 𝓝[>] m, (C.probe g).eval t < 0 :=
    ((C.probe g).continuous.continuousAt.continuousWithinAt).eventually
      (gt_mem_nhds h₂)
  obtain ⟨t,ht,hm',ha'⟩ := (hx.and (show ∀ᶠ t in 𝓝[>] m, m < t ∧ t < C.a from
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)))).exists
  exact ⟨⟨l,l,t,C.a,C.a,hl,le_rfl,hm.trans hm',ha',le_rfl,C.aξ,
    hp.trans_lt hm',C.max_a,h₁,h₁,ht,C.pin_a g,C.pin_a g⟩⟩

theorem earlier_fit {x y : ℝ} (h : C.fits y) (hxy : x < y) :
    ∃ t, x < t ∧ t < y ∧ C.fits t := by
  have ho : IsOpen {t | C.fits t} := by
    unfold fits
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hf : ∀ᶠ t in 𝓝[<] y, C.fits t := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds h)
  obtain ⟨t,ht,hm,ha⟩ := (hf.and (show ∀ᶠ t in 𝓝[<] y, t < y ∧ x < t from
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hxy)))).exists
  exact ⟨t,ha,hm,ht⟩

end Layout

end
end SPR.N9.Relocate
