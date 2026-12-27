import SPR.N9.Separated.Rows
import SPR.N5.Saturation.Ratio
import SPR.N5.FixedFirst.Positions

/-!
# Select the two local numerators with the same interface coefficient

The low block supplies a positive leading margin. The high block may
have all six of its intervals nondegenerate.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

/-- A strict low side with the extra margin at infinity. -/
def Ready (L : RawBox 5) (c : ℝ[X]) : Prop :=
  c.natDegree = 4 ∧ 0 < c.coeff 4 ∧ 0 ≤ c.coeff 3 ∧
    c.coeff 3 * L.upper 5 < c.coeff 4 * L.lower 4 ∧
    ∀ a, L.Contains a → ∀ w : ℝ, 0 < Segment.pairing a c w

/-- The only three locations needed by a hard low block. -/
def Active (L : RawBox 5) : Prop :=
  L.lower 0 < L.upper 0 ∧ L.lower 1 < L.upper 1 ∧ L.lower 4 < L.upper 4

private theorem proper {L : RawBox 5} (hs : L.Stable) (hm : ¬ Active L) :
    ∃ c : ℝ[X], c.natDegree = 4 ∧
      ∀ a, L.Contains a → a.coeff 5 * c.coeff 3 < a.coeff 4 * c.coeff 4 ∧
        ∀ w : ℝ, 0 < ratioRe a c w := by
  rcases (L.ordered 0).eq_or_lt with h | h₀
  · obtain ⟨c, hd, hc, _⟩ := N5.Proper.bottomFixed hs h
    exact ⟨_, hd, hc⟩
  rcases (L.ordered 1).eq_or_lt with h | h₁
  · obtain ⟨c, hd, hc, _⟩ := N5.FixedFirst.strict hs h
    exact ⟨_, hd, hc⟩
  have h₄ : L.lower 4 = L.upper 4 :=
    (L.ordered 4).eq_or_lt.resolve_right (fun h ↦ hm ⟨h₀,h₁,h⟩)
  obtain ⟨c, hd, hc, _⟩ := N5.FixedFourth.fourthFixed hs h₄
  exact ⟨_, hd, hc⟩

theorem ready {L : RawBox 5} (hs : L.Stable) (hm : ¬ Active L) : ∃ c, Ready L c := by
  obtain ⟨c, hd, hc⟩ := proper hs hm
  have hw (a) (ha : L.Contains a) :=
    (Segment.frequencySPR_iff_pairing_pos (hs a ha)).mp (hc a ha).2
  have hn := Witness.weak_coefficients hs (hd.le.trans (by decide : 4 ≤ 5))
    (fun a ha w ↦ (hw _ ha w).le)
  let v : Fin 6 → ℝ := fun i ↦ if i = 5 then L.upper i else L.lower i
  have hv (i) : L.lower i ≤ v i ∧ v i ≤ L.upper i := by
    dsimp only [v]
    split <;> constructor <;> first | exact L.ordered _ | exact le_rfl
  have hp := (hc _ (L.contains_polynomial v hv)).1
  have h₅ : (polynomial v).coeff 5 = v 5 := polynomial_coeff v 5
  have h₄ : (polynomial v).coeff 4 = v 4 := polynomial_coeff v 4
  rw [h₅, h₄, show v 4 = L.lower 4 by simp [v], show v 5 = L.upper 5 by simp [v]] at hp
  have ht := pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg
    ((L.positive 5).le.trans (L.ordered 5)) (hn _)) hp) (L.positive 4).le
  exact ⟨c, hd, ht, hn _, by linarith only [hp], hw⟩

theorem select (hl : (low K).Stable) (hh : (high K).Stable) (hs : (high K).Solved)
    (hm : ¬ Active (low K)) :
    ∃ c d, Ready (low K) c ∧ Fits (high K) (c.coeff 3 / c.coeff 4) d := by
  obtain ⟨c, hc⟩ := ready hl hm
  have hr := div_nonneg hc.2.2.1 hc.2.1.le
  have hx : (c.coeff 3 / c.coeff 4) * (high K).upper 1 < (high K).lower 0 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hc.2.1, mul_comm ((high K).lower 0)]
    exact hc.2.2.2.1
  obtain ⟨d, hd⟩ := (N5.Saturation.interval hh hs hr).mpr hx
  exact ⟨c,d,hc,hd⟩

end
end SPR.N9.Separated
