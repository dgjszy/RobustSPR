import SPR.N8.Rigidity.Rows
import SPR.N8.Origin.Synthesis

/-!
# The weak ray on the same ordinary box

Every selection of an actual contact certificate of a failed stable
octic box with a weak solution gives the same unit reference. Consequently
two nonproportional weak numerators already imply strict feasibility
on that very box, including all its boundary members.
-/

namespace SPR.N8

open Polynomial SPR.General

noncomputable section

variable {K : Box 8} (hs : K.Stable) (hf : ¬ K.HasSPR)

include hs hf in
/-- All nonzero weak solutions are positive multiples of the one reference. -/
theorem weak_ray (D : K.ContactCertificate) {f : ℝ[X]} (hn : f ≠ 0)
    (hd : f.natDegree ≤ 8) (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w) :
    ∃ c : ℝ, 0 < c ∧ f = numeratorPoly D.weak * C c := by
  obtain ⟨c,he⟩ := rigid_rows hs hf D hd fun i ↦
    weak_rows hs hd hw _ (K.compactRow_mem (D.member i) (D.coordinate_mem i))
  have ha := K.contains_monicPoly K.lower (fun j ↦ ⟨le_rfl,K.ordered j⟩)
  have hp := (weak_numerator_degree ha.1 ha.2.1 (hs _ ha) hd hn (hw _ ha)).1
  rw [he,leadingCoeff_mul,leadingCoeff_C] at hp
  exact ⟨c,pos_of_mul_pos_right hp (weakReference_properties hs D).2.2.1.le,he⟩

include hs hf in
/-- Uniqueness concerns the unit weak reference, not the set of selected contacts. -/
theorem same_weak (D E : K.ContactCertificate) : D.weak = E.weak := by
  obtain ⟨hn,_,_,hw,_⟩ := weakReference_properties hs E
  obtain ⟨c,hc,he⟩ := weak_ray hs hf D hn (natDegree_numeratorPoly_le _) hw
  have h : E.weak = c • D.weak := by
    funext j
    rw [← coeff_numeratorPoly E.weak j,he,coeff_mul_C,coeff_numeratorPoly]
    exact mul_comm _ _
  have hi := E.weak_norm
  rw [h,norm_smul,Real.norm_of_nonneg hc.le,D.weak_norm,mul_one] at hi
  rw [h,hi,one_smul]

include hs in
/-- Two distinct weak directions suffice on the original closed box. -/
theorem hasSPR_of_two_weak {f g : ℝ[X]} (hn : f ≠ 0) (hm : g ≠ 0)
    (hd : f.natDegree ≤ 8) (he : g.natDegree ≤ 8)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w)
    (hv : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a g w)
    (hne : ∀ c : ℝ, 0 < c → g ≠ f * C c) : K.HasSPR := by
  by_contra h
  obtain ⟨W,_⟩ := witness_of_weak hs h hn hd hw
  obtain ⟨c,hc,hf'⟩ := weak_ray hs h W.cert hn hd hw
  obtain ⟨d,hp,hg⟩ := weak_ray hs h W.cert hm he hv
  apply hne (d/c) (div_pos hp hc)
  rw [hg,hf',mul_assoc,← map_mul,mul_div_cancel₀ _ hc.ne']

end
end SPR.N8
