import SPR.N9.PeakCone.Tail

/-!
# The right-hand value forces gain at most ten
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

namespace Peak
variable (P : Peak)

/-- Only the physical value at the single reflected point remains to be supplied. -/
def Reflected :=
  ∀ x b : ℝ, 10 < P.l → x*P.l = 2 → x*b < P.a → P.U+2*P.a*P.δ ≤ P.a^2+b →
    P.Probe x (P.multiplier b x)

theorem gain (h : P.AtPeak) (hf : P.Reflected) : P.l ≤ 10 := by
  by_contra! hl
  have hu := P.paid_right h (P.bounds h) hl
  have hu' := (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) P.ap.le) P.δ0)).trans hu
  obtain ⟨j,hj,hq⟩ := P.choose h P.lp.le le_rfl (P.U0.trans_le hu') h.second
  let x := 2/P.l
  let b := P.reward j P.l-P.a^2
  have hx : x*P.l = 2 := div_mul_cancel₀ _ P.lp.ne'
  have hb : P.U+2*P.a*P.δ ≤ P.a^2+b := by unfold b; linarith
  obtain ⟨hx',hc,ht⟩ := P.right hj (P.U0.trans_le (hu'.trans hq)) hx hl (b := b) rfl
  exact P.bad_probe h hx hc ht hu' (hf x b hl hx hx' hb)

theorem live4 (h : P.AtPeak) : P.live 4 :=
  ⟨.inr (.inr rfl),P.slope4 (P.bounds h)⟩

theorem total_pos (h : P.AtPeak) : 0 < total 4 P.a P.e P.l := by
  obtain ⟨j,hj,hr⟩ := P.initial h
  exact P.positive4 hj hr

theorem expenses {i : Fin 5} (ht : 0 < P.T i (P.l-P.δ)) :
    P.T i (P.l-P.δ) ≤ total 4 P.a P.e P.l ∧ 1-P.a < P.D i := by
  obtain ⟨hm,hu⟩ := P.active (sub_nonneg.mpr P.δl) (sub_le_self _ P.δ0) ht
  obtain ⟨hm,hx⟩ := hm
  have hy : 1+P.e < m i := by
    rcases hm with h'|h'|h' <;> rw [h'] at hx ⊢ <;>
      norm_num [slope,N] at hx ⊢ <;> linarith
  have hz := P.bend_le (.inr hm) (by linarith)
  exact ⟨hu.trans (add_le_add hz.1 (mul_le_mul_of_nonneg_left hz.2 P.lp.le)),
    by unfold D p; linarith [P.k0]⟩

end Peak

end
end SPR.N9.PeakCone
