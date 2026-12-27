import SPR.N9.TwinSlide.Limit
import SPR.N9.Crossing.Limit
import SPR.N9.EndPair.Impossible

/-!
# Use both estimates on the same limiting model
-/
namespace SPR.N9.TwinSlide
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology
open Normal Across45 Ratio
variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

theorem ceiling (u : Run K b) (h : u.Wide) (hw : ∀ j, K.lower j < K.upper j)
    (hd : u.d = word) : Crossing.Ceiling (u.model h hw) := by
  have hp : 0 < u.z true false 1 := by
    rw [← u.z_zero]
    exact u.true_eo false false (by decide)
  obtain ⟨φ,hφ,hz⟩ := u.subroot true false 1
  have ht (i : Fin 10) (hi : 0 < i) :
      Tendsto (fun j ↦ ((u.s (φ j)).t i)⁻¹) atTop (𝓝 ((u.t i)⁻¹)) :=
    ((u.tend_t i).comp hφ.tendsto_atTop).inv₀ (u.nonneg 0 |>.trans_lt
      (u.strictMono hi)).ne'
  have hg := ht 4 (by decide)
  exact le_of_tendsto_of_tendsto (((hz.inv₀ hp.ne').sub hg).mul ((ht 1 (by decide)).sub hg))
    (hg.mul (hg.sub (ht 5 (by decide)))) (Eventually.of_forall fun j ↦
      (Crossing.transfer (frame (u.s (φ j)).R ((u.repeats _).trans hd))).le)

theorem impossible (u : Run K b) (h : u.Wide) (hw : ∀ j, K.lower j < K.upper j)
    (hd : u.d = word) : False := by
  have hc := ceiling u h hw hd
  have ht := credit u h hw hd
  have hx : ∃ M : Model word, Crossing.Ceiling M ∧ Credit M :=
    hd ▸ (show ∃ M : Model u.d, Crossing.Ceiling M ∧ Credit M from ⟨u.model h hw,hc,ht⟩)
  obtain ⟨M,h₁,h₂⟩ := hx
  exact EndPair.Chart.impossible ⟨.eight,M,fun _ ↦ h₁,fun _ ↦ h₂⟩

end
end SPR.N9.TwinSlide
