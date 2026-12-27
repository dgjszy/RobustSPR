import SPR.N9.Separated.Seven
import SPR.N9.Separated.Test

/-!
# Uniform stability of the entire physical family

The argument does not depend on the synthesis conclusion. The same
separators work when the source intervals are closed singletons.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

open General.Split

theorem stable_near (hl : (low K).Stable) (hh : (high K).Stable) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ hs : 0 < s, (family K (sq_pos_of_pos hs)).Stable := by
  obtain ⟨x,hx⟩ := choose_cuts hl
  obtain ⟨y,hy⟩ := choose_cuts hh
  filter_upwards [order hx hy, lower_cuts hx, middle_cut K, upper_cuts hy]
    with s hm h₁ h₂ h₃
  intro hs
  apply stability _ (hm hs).2 (hm hs).1
  intro i p v hv
  apply seven_sign (x := x) (y := y) (s := s) p (fun j ↦ h₁ j p v hv) _ _ i
  · have ht := h₂ p v hv
    rw [← bridge_eq p v hs] at ht
    exact pos_of_mul_pos_right ht (sq_nonneg s)
  intro j
  have ht := h₃ j p v hv
  rw [← upper_eq p v hs, mul_left_comm] at ht
  exact pos_of_mul_pos_right ht (pow_pos hs 4).le

theorem from_square {P : ℝ → Prop}
    (ha : ∀ᶠ s : ℝ in 𝓝 0, 0 < s → P (s ^ 2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → P h := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp ha
  refine ⟨r^2,sq_pos_of_pos hr,fun h hh ht ↦ ?_⟩
  have hs := Real.sqrt_pos.mpr hh
  have hb : Real.sqrt h ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
    nlinarith only [ht, Real.sq_sqrt hh.le, hr, hs]
  have hx : P ((Real.sqrt h)^2) := he hb hs
  rwa [Real.sq_sqrt hh.le] at hx

theorem stable (hl : (low K).Stable) (hh : (high K).Stable) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, ∀ hp : 0 < h, h < δ → (family K hp).Stable := by
  have ht : ∀ᶠ s : ℝ in 𝓝 0, 0 < s → ∀ hp : 0 < s^2, (family K hp).Stable := by
    filter_upwards [stable_near hl hh] with s he
    exact fun hs _ ↦ he hs
  obtain ⟨δ,hδ,hf⟩ := from_square (P := fun h ↦ ∀ hp : 0 < h, (family K hp).Stable) ht
  exact ⟨δ,hδ,fun h hp hd ↦ hf h hp hd hp⟩

end
end SPR.N9.Separated
