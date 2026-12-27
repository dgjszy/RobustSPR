import SPR.N9.Separated.Selection
import SPR.N9.Separated.Junction

/-!
# Synthesis from a quartic on the low side

The interface coefficient is selected once, with no dependence on
the actual source coefficients or the testing frequency.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

theorem combine (hc : Ready (low K) c) (hd : Fits (high K) (c.coeff 3 / c.coeff 4) d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → Works K h (numerator h (profile c d)) := by
  have hl (v) (hv : v ∈ Icc K.lower K.upper) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hu : x < 1) :
      0 < surface (profile c d) v x 0 := by
    obtain ⟨t, ht, rfl⟩ := back hx.1 hu
    have he := on_left hc.1.le d v (Real.sqrt t)
    rw [Real.sq_sqrt ht] at he
    have hp := hc.2.2.2.2 _ (mem_low hv) (Real.sqrt t)
    rw [← he] at hp
    exact pos_of_mul_pos_left hp (by positivity)
  have hr (v) (hv : v ∈ Icc K.lower K.upper) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      0 < surface (profile c d) v 1 y := by
    rcases hy.2.eq_or_lt with he | he
    · rw [he, at_top]
      exact mul_pos (mul_pos hc.2.1 hd.2.2.1) ((K.positive _).trans_le (hv.1 _))
    obtain ⟨t, ht, rfl⟩ := back hy.1 he
    have h := on_right hc.2.1 hd.1 hd.2.1 v (Real.sqrt t)
    rw [Real.sq_sqrt ht] at h
    have hp := mul_pos hc.2.1 (hd.2.2.2 _ (mem_high hv) (Real.sqrt t))
    rw [← h] at hp
    exact pos_of_mul_pos_left hp (by positivity)
  obtain ⟨δ, hδ, hpos⟩ := uniform_square (continuous_surface (profile c d)) hl hr
  refine ⟨δ, hδ, fun h hh he ↦ ⟨?_, fun v hv t ht ↦ ?_⟩⟩
  · exact show 0 < h^3 * (c.coeff 4 * d.coeff 5) from
      mul_pos (pow_pos hh _) (mul_pos hc.2.1 hd.2.2.1)
  rw [physical _ _ ht hh.le]
  exact mul_pos (hpos h hh he v hv t ht) (by positivity)

theorem positive (hl : (low K).Stable) (hh : (high K).Stable) (hs : (high K).Solved)
    (hm : ¬ Active (low K)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → ∃ b, Works K h b := by
  obtain ⟨c,d,hc,hd⟩ := select hl hh hs hm
  obtain ⟨δ,hδ,hp⟩ := combine hc hd
  exact ⟨δ,hδ,fun h hh hl ↦ ⟨_,hp h hh hl⟩⟩

end
end SPR.N9.Separated
