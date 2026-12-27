import SPR.N9.Spaced.Origin

/-!
# Physical interpretation of the two genuine last-cell marks
-/

namespace SPR.N9.Spaced

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)

open Ratio

variable (B : Spur.Source true)


open SPR.N9.Origin

theorem late : ∃ F : Data, F.toLayout = B.layout ∧ F.H = B.H ∧ F.E = B.E ∧
    F.D = B.W ∧ F.ε = B.ε ∧
    F.S F.L F.r = F.γ * F.T F.r * F.H.eval F.r ∧
    (∀ t, (taylor B.ε (B.D.Q true true)).eval t =
      B.S.coeff 8 * (F.S F.L t + F.δ * F.X t * F.E.eval t)) ∧
    (∀ t, (taylor B.ε (B.D.Q false true)).eval t =
      B.S.coeff 8 * (F.q t + F.δ * F.X t * F.E.eval t)) ∧ Late F := by
  obtain ⟨F,hf,hh,he',hd',hε,h₀,h₁,h₂⟩ := B.full
  refine ⟨F,hf,hh,he',hd',hε,h₀,h₁,h₂,?_⟩
  constructor
  · unfold Recenter
    rw [he',hd',hε]
    exact fun _ h ↦ ⟨B.earlier _ h,B.earlier _ h⟩
  · change F.toLayout.j < F.toLayout.m
    rw [hf]
    exact sub_lt_sub_right (B.left.left 7 (by decide) (by decide)) _
  · have hm : (taylor B.ε (B.D.Q false true)).eval F.m = 0 := by
      change (taylor B.ε (B.D.Q false true)).eval F.toLayout.m = 0
      rw [hf]
      exact (moved _ _ B.m).trans (B.left.zero false true (by decide) (by decide))
    rw [h₂] at hm
    exact (mul_eq_zero.mp hm).resolve_left B.pos.ne'
  · intro t ht
    rw [hε] at ht
    exact nonneg_of_mul_nonneg_right ((h₁ t).symm.trans_ge (B.nonneg _ _ ht)) B.pos
  · intro t ht
    rw [hε] at ht
    exact nonneg_of_mul_nonneg_right ((h₂ t).symm.trans_ge (B.nonneg _ _ ht)) B.pos
  · rw [hε]
    refine ⟨B.ε - edge B,sub_pos.mpr (ee B),sub_lt_self _ (ep B),?_⟩
    intro ρ hr _
    have hp := product B (s := B.ε - ρ) (by linarith only [hr])
    change (F.toLayout.m + ρ) * (F.toLayout.p + ρ) < (F.toLayout.h + ρ) * (F.toLayout.l + ρ)
    rw [hf]
    simp only [Source.layout]
    linarith only [hp]

end
end SPR.N9.Spaced

