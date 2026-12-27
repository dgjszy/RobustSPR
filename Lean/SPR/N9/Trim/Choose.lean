import SPR.N9.Trim.Family

/-!
# A positive open range of perturbed physical losses
-/
namespace SPR.N9.Trim
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

variable {K J : Box 9} {b f : ℝ[X]} {d : Pattern} {x c r : ℝ}

/-- Retain a positive amount of slack for the constant in the original
physical box. The old failure inside the translate then continues to obstruct. -/
theorem slack (E : Exclusion) (R : Realization K b d) (hp : d.chart = .positive)
    (hw : ∀ j, K.lower j < K.upper j) :
    ∃ c : ℝ, ∃ hc : 0 < c, c < start R.ref ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Ioo (0 : ℝ) δ, ∃ h : Cut K x, ¬ (box h.thin hc.le zero_le_one).HasSPR := by
  obtain ⟨c,hc,hl⟩ := exists_between (start_pos R.ref)
  obtain ⟨s,hs,hu,_,_,_,_,⟨S⟩⟩ := layer E R hp hc hl
  have h₀ := sub_pos.mpr (hw 0)
  have h₁ : 0 < (width K false).eval c := by
    rw [width,eval_sub]
    exact sub_pos.mpr (R.ref.edge_lt false hc)
  refine ⟨c,hc,hl,_,lt_min h₀ (mul_pos (sub_pos.mpr hu) h₁),?_⟩
  intro x hx
  let h : Cut K x := ⟨hw,hx.1,(lt_min_iff.mp hx.2).1⟩
  refine ⟨h,?_⟩
  rintro ⟨f,hf,hpos⟩
  exact S.support.failure S.ref ⟨f,hf,fun a ha ↦
    hpos a (h.nested hc.le hs.le hu.le (lt_min_iff.mp hx.2).2.le ha)⟩

theorem Cut.stage (h : Cut K x) (H : Reference K b) (hc : 0 ≤ c) (hr : 0 < r) :
    Stage H x (box h.thin hc hr.le) c r := by
  have hi := physical (h.ref H).stable hc hr.le
  refine ⟨hr,?_,?_,?_⟩
  · rw [hi,lower_end,h.low]
  · intro m
    rw [hi,odd_full]
    cases m
    · rw [h.low]
    have he := h.length true
    rw [width,width,h.low,if_pos rfl,sub_zero] at he
    rw [sub_left_inj.mp he]
  rw [width,hi,hi,lower_end,upper_end,add_sub_cancel_left,h.length,
    if_neg Bool.false_ne_true,if_neg Bool.false_ne_true,map_sub,taylor_C]

end
end SPR.N9.Trim
