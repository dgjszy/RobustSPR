import SPR.N9.Crossing.Reach

/-!
# The same true pole and the same three rows after reciprocal passage
-/
namespace SPR.N9.Crossing
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology
open Normal Across45
variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

def Ceiling (M : Model d) : Prop :=
  ((M.D.z true false 1)⁻¹ - (M.t 4)⁻¹) * ((M.t 1)⁻¹ - (M.t 4)⁻¹) ≤
    (M.t 4)⁻¹ * ((M.t 4)⁻¹ - (M.t 5)⁻¹)

theorem ceiling (u : Run K b) (h : u.Wide) (hw : ∀ j, K.lower j < K.upper j)
    (hd : u.d = word) : Ceiling (u.model h hw) := by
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
      (sample (u.s (φ j)) ((u.repeats _).trans hd)).le)

end
end SPR.N9.Crossing
