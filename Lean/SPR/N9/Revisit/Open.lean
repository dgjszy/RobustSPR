import SPR.N9.Revisit.Double

/-!
# Use strict values at the limiting slope before moving the cut
-/
namespace SPR.N9.Relocate
noncomputable section

open Polynomial Bands Ratio Shift Terminal
open SPR.N9.Terminal.Frame

namespace Layout
variable (C : Layout)

open Set Filter Topology

theorem open_tests (a b : ℝ → ℝ) (g : ℝ) (ha : Continuous a) (hb : Continuous b) :
    IsOpen {x | C.acceptable (a x) g (b x)} := by
  have hh (y : ℝ) : IsOpen {x | (C.trial (a x) g (b x)).eval y < 0} := by
    simp only [C.trial_read]
    exact isOpen_lt (by fun_prop) continuous_const
  exact (hh _).inter ((hh _).inter (hh _))

theorem before_max {g e x y : ℝ} (h : C.acceptable y g e) (hxy : x < y) :
    ∃ t, x < t ∧ t < y ∧ C.acceptable t g e := by
  have ho := C.open_tests id (fun _ => e) g continuous_id continuous_const
  have hf : ∀ᶠ t in 𝓝[<] y, C.acceptable t g e :=
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds h)
  obtain ⟨t,ht,hm,ha⟩ := (hf.and (show ∀ᶠ t in 𝓝[<] y, t < y ∧ x < t from
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hxy)))).exists
  exact ⟨t,ha,hm,ht⟩

theorem open_intercept {g t : ℝ} (h : C.acceptable t g 0) :
    ∃ e, 0 < e ∧ C.acceptable t g e := by
  have ho := C.open_tests (fun _ => t) id g continuous_const continuous_id
  have hf : ∀ᶠ e in 𝓝[>] (0:ℝ), C.acceptable t g e :=
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds h)
  exact (Eventually.and (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin) hf).exists

end Layout

end
end SPR.N9.Relocate
