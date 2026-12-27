import SPR.N9.ThreeMoves.Ends

/-!
# Transfer the two early sign changes including a coincident contact
-/
namespace SPR.N9.Relocate.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

abbrev midCut := (C.z+C.ρ)/2

def newGate (g e : ℝ) := Gateway (C.moved g e C.midCut) true C.α
  (min C.r C.ρ) (max C.r C.ρ) C.ξ

theorem mid_pos : 0 < C.midCut := by
  have hρ := C.origin.trans (C.ωα.trans C.αρ)
  unfold midCut
  exact div_pos (add_pos C.zpos hρ) two_pos

theorem mid_le : C.midCut ≤ C.cutPoint := by
  unfold midCut
  linarith only [show C.z ≤ C.cutPoint from le_max_left _ _,
    show C.ρ ≤ C.cutPoint from le_max_right _ _]

theorem keep_pin {t g e a : ℝ} {s : Bool} (h : Signed s (C.base.eval a))
    (hz : (C.sheet false true).eval a = 0) :
    Signed s ((C.moved g e t).eval a) := by
  rw [C.move_fixed (.inr hz)]
  exact C.kept h (.inr hz)

theorem near_pair {g e l m : ℝ} (hl : C.α < l) (hm : l < m) (ha : m < C.a)
    (hp : min C.r C.ρ ≤ m) (h₁ : 0 < (C.moved g e C.midCut).eval l)
    (h₂ : (C.moved g e C.midCut).eval m < 0) : Nonempty (C.newGate g e) := by
  have hpina : 0 < (C.moved g e C.midCut).eval C.a := by
    apply C.keep_pin (s := true)
    · rw [base,taylor_eval,a,sub_add_cancel]
      exact contact C.ok C.threeL
    rw [sheet,taylor_eval,a,sub_add_cancel]
    exact C.threeL.zero _ _ (by decide) (by decide)
  have hx : ∀ᶠ t in 𝓝[>] m, (C.moved g e C.midCut).eval t < 0 :=
    ((C.moved g e C.midCut).continuous.continuousAt.continuousWithinAt).eventually
      (gt_mem_nhds h₂)
  obtain ⟨t,ht,hm',ha'⟩ := (hx.and (show ∀ᶠ t in 𝓝[>] m, m < t ∧ t < C.a from
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)))).exists
  exact ⟨⟨l,l,t,C.a,C.a,hl,le_rfl,hm.trans hm',ha',le_rfl,C.aξ,
    hp.trans_lt hm',C.max_a,h₁,h₁,ht,hpina,hpina⟩⟩

/-- When z=ρ the extra term increases the slope in the oriented factor z−t. -/
theorem same_gate {g e : ℝ} (hg : 0 < g) (he : 0 < e) (hz : C.z = C.ρ) :
    Nonempty (C.newGate g e) := by
  let f := fun t => C.coreValue e e t +
    C.shiftedStrip.eval t * (g*t) * (C.sheet false true).eval t
  have hf : Continuous f := by unfold f coreValue; fun_prop
  have hp : 0 < f C.z := by
    have hS : (C.sheet true false).eval C.z = 0 := by
      rw [sheet,taylor_eval,z,sub_add_cancel]
      exact C.one.zero _ _ (by decide) (by decide)
    have hb := C.old_z
    rw [C.base_read,C.second_z,add_zero,mul_right_comm] at hb
    have hv := C.zη.trans C.ηv
    have ho := hv.trans (C.vy.trans C.yO)
    have hh := pos_of_mul_pos_left hb
      (mul_pos_of_neg_of_neg (sub_neg.mpr C.zη) (sub_neg.mpr ho)).le
    have hi := C.zη.trans C.ηi
    unfold f coreValue
    rw [hS,mul_zero,sub_zero,C.shifted_formula hi.ne (hi.trans C.ik).ne
      (hi.trans (C.ik.trans C.kn)).ne]
    linarith only [mul_pos hh (add_pos (mul_pos he C.zpos) he),
      mul_pos (mul_pos hh (C.ratio_before hi)) (mul_pos hg C.zpos)]
  have heq (t : ℝ) : (C.moved g e C.midCut).eval t = (C.z-t)*f t := by
    unfold f
    rw [moved_read,trial_read,second,C.Fplus,coreValue,cutPoint,midCut,← hz,max_self]
    ring
  have hl : ∀ᶠ t in 𝓝[<] C.z, 0 < f t :=
    hf.continuousAt.continuousWithinAt.eventually (lt_mem_nhds hp)
  have hr : ∀ᶠ t in 𝓝[>] C.z, 0 < f t :=
    hf.continuousAt.continuousWithinAt.eventually (lt_mem_nhds hp)
  obtain ⟨l,h₁,h₂,h₃⟩ := (hl.and (show ∀ᶠ t in 𝓝[<] C.z, t < C.z ∧ C.α < t from
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds C.αz)))).exists
  obtain ⟨m,h₄,h₅,h₆⟩ := (hr.and (show ∀ᶠ t in 𝓝[>] C.z, C.z < t ∧ t < C.a from
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (C.zr.trans C.ra))))).exists
  apply C.near_pair h₃ (h₂.trans h₅) h₆ ((min_le_right _ _).trans (hz ▸ h₅.le))
  · rw [heq]
    exact mul_pos (sub_pos.mpr h₂) h₁
  rw [heq]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr h₅) h₄

end
end SPR.N9.Relocate.Layout
