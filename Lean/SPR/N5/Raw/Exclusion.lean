import SPR.N5.Raw.Band

/-!
# Quintic synthesis for variable leading coefficients

The ordered roots needed in the sign test are obtained directly by
continuity. No assertion of simplicity or monicity of the edges is needed.
-/

namespace SPR.N5.Raw

open General General.Regular

/-- Eight ordered values contradict the positive leading coefficient. -/
theorem exclusion (D : Diagram 5) : False := by
  obtain ⟨_, _, h₂, h₃, h₄, h₅⟩ := word D
  have f₂ := (row D 2 (e := true) h₂).2.2.1 (D.down 2 (by decide))
  have f₃ := (row D 3 (e := true) h₃).2.2.2 (D.up 3 (by decide))
  have g₄ := (row D 4 (e := false) h₄).2.2.1 (D.down 4 (by decide))
  have g₅ := (row D 5 (e := false) h₅).2.2.2 (D.up 5 (by decide))
  have g₂ := (D.data.toWeak.edge_lt false (D.pos 2)).trans f₂
  obtain ⟨a, ha, ha₂, hga⟩ := root_down (D.pos 2) (edge_zero D.K false) g₂
  have fa := D.data.toWeak.edge_lt false ha
  rw [hga] at fa
  obtain ⟨b, hab, hb₂, hfb⟩ := root_down ha₂ fa f₂
  obtain ⟨c, h₂c, hc₃, hfc⟩ := root_up (D.increasing (by decide)) f₂ f₃
  obtain ⟨d, h₄d, hd₅, hgd⟩ := root_up (D.increasing (by decide)) g₄ g₅
  let v : Fin 8 → ℝ := ![a, b, D.t 2, c, D.t 3, D.t 4, d, D.t 5]
  have hv : StrictMono v := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hab
    · exact hb₂
    · exact h₂c
    · exact hc₃
    · exact D.increasing (show (3 : Fin 6) < 4 by decide)
    · exact h₄d
    · exact hd₅
  apply (band_top D).exclusion hv
  intro i
  fin_cases i <;> norm_num [v]
  · exact (band_low D ha hga).le
  · exact (band_high D (ha.trans hab) hfb).le
  · exact (band_pos D 2 h₂).le
  · exact (band_high D ((D.pos 2).trans h₂c) hfc).le
  · exact (band_pos D 3 h₃).le
  · exact (band_neg D 4 h₄).le
  · exact (band_low D ((D.pos 4).trans h₄d) hgd).le
  · exact (band_neg D 5 h₅).le

/-- The monic theorem one order higher suffices. -/
theorem synthesis (hp : P 6) : V 5 := by
  intro K hs
  by_contra hf
  obtain ⟨D⟩ := diagram_of_failure (by decide) hs hf hp
  exact exclusion D

end SPR.N5.Raw
