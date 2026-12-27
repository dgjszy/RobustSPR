import SPR.N9.FreePin.Pass

/-!
# A degree-eight choice forbids an interior downward crossing
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

namespace Tests

variable {C} {W : ℝ[X]} (h : C.Tests W)
include h

private theorem impossible {e b t : ℝ} (he : 0 < e) (hl : e < 1)
    (h₁ : C.π < b) (h₂ : b < t) (h₃ : C.s < t) (h₄ : t < C.K)
    (hb : 0 < (C.blend W e).eval b) (ht : (C.blend W e).eval t < 0) : False := by
  have hρ : C.r < C.ρ := C.ra.trans C.aρ
  have hg : Gateway (C.blend W e) true C.α (min C.r C.ρ) (max C.r C.ρ) C.ξ := by
    rw [min_eq_left hρ.le,max_eq_right hρ.le]
    exact ⟨C.z,C.z,C.a,C.η,C.η,C.αz,le_rfl,C.za,C.aη,le_rfl,C.ηξ,C.ra,C.ρη,
      C.raise he hl C.signz h.first,C.raise he hl C.signz h.first,
      C.lower he hl C.signa h.low,C.raise he hl C.signη h.next,C.raise he hl C.signη h.next⟩
  apply Terminal.Chart.impossible
  refine ⟨C.toFrame,b,h₁,t,h₂,h₃,h₄,C.blend W e,C.degree h.bound _,⟨C.delta W e,rfl⟩,hg,
    C.raise he hl C.sign0 h.start,C.lower he hl C.signω h.second,
    C.lower he hl C.signα h.third,C.lower he hl C.signπ h.before,hb,ht,
    C.raise he hl C.signK h.after,C.lower he hl C.signv h.down,
    C.raise he hl C.signx h.up,C.lower he hl C.signY h.firstY,
    C.raise he hl C.signγ h.nextY,C.lower he hl C.signy h.late,
    C.fixed C.signp ?_,C.lower he hl C.signN h.under,C.lower he hl C.signδ h.above,
    C.fixed C.signq ?_⟩
  · rw [sheet,taylor_eval,p,sub_add_cancel]
    exact C.seven.zero _ _ (by decide) (by decide)
  · rw [sheet,taylor_eval,q,sub_add_cancel]
    exact C.sevenH.zero _ _ (by decide) (by decide)

/-- No positive value can be followed by a negative one in this interval. -/
theorem persist {b t : ℝ} (h₁ : C.π < b) (h₂ : b < t) (h₃ : C.s < t) (h₄ : t < C.K)
    (hb : 0 < C.bid W b) : 0 ≤ C.bid W t := by
  by_contra! ht
  have hp : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have hl : ∀ᶠ e in 𝓝[>] (0:ℝ), e < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨e,he,hl,hb,ht⟩ := (hp.and (hl.and ((C.positive hb).and (C.negative ht)))).exists
  exact h.impossible he hl h₁ h₂ h₃ h₄ hb ht

/-- The actual u has a strict sign before taking the limit. -/
theorem at_u {b : ℝ} (h₁ : C.π < b) (h₂ : b < C.u)
    (hu : C.bid W C.u ≤ 0) : C.bid W b ≤ 0 := by
  by_contra! hb
  have hp : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have hl : ∀ᶠ e in 𝓝[>] (0:ℝ), e < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨e,he,hl,hb⟩ := (hp.and (hl.and (C.positive hb))).exists
  exact h.impossible he hl h₁ h₂ C.su (C.ui.trans C.iK) hb (C.lower he hl C.signu hu)

end Tests

end
end SPR.N9.FreePin.Layout
