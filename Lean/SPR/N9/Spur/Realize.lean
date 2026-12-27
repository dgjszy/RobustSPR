import SPR.N9.Spur.Physical
import SPR.N9.Spur.Factors

/-!
# Both genuine widths on the four spectra and the old ray before translation
-/

namespace SPR.N9.Spur

noncomputable section


open Polynomial Bands Origin SPR.N8
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair)

namespace Source

variable {b : Bool} (B : Source b)

abbrev γ := B.μ / B.S.coeff 8
abbrev δ := B.ν / B.S.coeff 8

theorem warm {L : Pair} (hs : ∀ t, B.S.eval t = B.S.coeff 8 * B.layout.S L t)
    (t : ℝ) (h : -B.ε ≤ t) : 0 ≤ B.layout.S L t :=
  nonneg_of_mul_nonneg_right ((hs t).symm.trans_ge (B.nonneg _ _ h)) B.pos

theorem finish {L : Pair} (hs : ∀ t, B.S.eval t = B.S.coeff 8 * B.layout.S L t) :
    B.layout.S L B.layout.l = B.γ * B.layout.T B.layout.l * B.H.eval B.layout.l := by
  have he := B.base B.layout.l
  rw [hs,show B.layout.X B.layout.l = 0 by simp [Layout.X],mul_zero,zero_mul,zero_add] at he
  rw [γ]
  have := B.pos
  field_simp
  linear_combination he

theorem first_law {L : Pair} (hs : ∀ t, B.S.eval t = B.S.coeff 8 * B.layout.S L t) :
    B.layout.S L B.layout.r = B.γ * B.layout.T B.layout.r * B.H.eval B.layout.r := by
  have he := B.base B.layout.r
  rw [hs,show B.layout.X B.layout.r = 0 by simp [Layout.X],mul_zero,zero_mul,zero_add] at he
  rw [γ]
  have := B.pos
  field_simp
  linear_combination he

section

variable {L : Pair} (hs : ∀ t, B.S.eval t = B.S.coeff 8 * B.layout.S L t)

include hs

theorem shifted (t : ℝ) :
    B.Q.eval t = B.S.coeff 8 * (B.layout.S L t + B.γ * core B.layout t * B.W.eval t) := by
  rw [← B.add_odd,hs,γ]
  have := B.pos
  field_simp

theorem first_up (t : ℝ) :
    (taylor B.ε (B.D.Q true true)).eval t =
      B.S.coeff 8 * (B.layout.S L t + B.δ * B.layout.X t * B.E.eval t) := by
  rw [← B.add_even,hs,δ]
  have := B.pos
  field_simp

theorem second_up (t : ℝ) :
    (taylor B.ε (B.D.Q false true)).eval t =
      B.S.coeff 8 * (B.layout.S L t + B.γ * core B.layout t * B.W.eval t+
        B.δ * B.layout.X t * B.E.eval t) := by
  rw [← B.add_even,B.shifted hs,δ]
  have := B.pos
  field_simp

end

theorem full :
    ∃ F : Data, F.toLayout = B.layout ∧ F.H = B.H ∧
      F.E = B.E ∧ F.D = B.W ∧ F.ε = B.ε ∧
      F.S F.L F.r = F.γ * F.T F.r * F.H.eval F.r ∧
      (∀ t, (taylor B.ε (B.D.Q true true)).eval t =
        B.S.coeff 8 * (F.S F.L t + F.δ * F.X t * F.E.eval t)) ∧
      (∀ t, (taylor B.ε (B.D.Q false true)).eval t =
        B.S.coeff 8 * (F.q t + F.δ * F.X t * F.E.eval t)) := by
  obtain ⟨L,hs⟩ := B.lower_form
  obtain ⟨Q,hq,hQ⟩ := B.upper_form
  have lo {t : ℝ} (h : 0 < t) := (neg_neg_of_pos B.ep).le.trans h.le
  have h₁ := B.first_up hs
  have h₂ := B.second_up hs
  have h₃ := B.shifted hs
  have hp := B.right.zero false true (by decide) (by decide)
  have hp' : (taylor B.ε (B.D.Q false true)).eval B.layout.p = 0 :=
    (moved _ _ B.p).trans hp
  rw [h₂] at hp'
  exact ⟨⟨B.layout,L,B.H,B.W,B.E,B.γ,B.δ,Q,hq,
    div_pos B.lo_pos B.pos,div_pos B.valid.lead B.pos,B.hdeg,B.ε,B.ep,B.neg,B.warm hs,
    B.upper,B.physical _,B.d0,B.physical _,B.hτ,B.ha,B.hu,B.hv,B.hx,B.hy,B.hp,
    B.finish hs,fun t ↦ mul_left_cancel₀ B.pos.ne' ((h₃ t).symm.trans (hQ t)),
    fun t h ↦ nonneg_of_mul_nonneg_right ((h₁ t).symm.trans_ge (B.nonneg _ _ (lo h))) B.pos,
    fun t h ↦ nonneg_of_mul_nonneg_right ((h₂ t).symm.trans_ge (B.nonneg _ _ (lo h))) B.pos,
    fun t h ↦ nonneg_of_mul_nonneg_right ((h₃ t).symm.trans_ge (B.nonneg _ _ (lo h))) B.pos,
    (mul_eq_zero.mp hp').resolve_left B.pos.ne'⟩,rfl,rfl,rfl,rfl,rfl,B.first_law hs,h₁,h₂⟩

end Source

end
end SPR.N9.Spur

