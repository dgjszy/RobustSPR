import SPR.N9.TwinSlide.Pass

/-!
# Preserve both required inequalities on the same limiting model
-/
namespace SPR.N9.TwinSlide
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology
open Normal Across45 Ratio
variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

theorem credit (u : Run K b) (h : u.Wide) (hw : ∀ j, K.lower j < K.upper j)
    (hd : u.d = word) : Credit (u.model h hw) := by
  have hr : 0 < u.z true true 3 := by
    rw [← u.z_zero]
    exact u.true_eo false true (by decide)
  have hn : 0 < u.z false true 1 := by
    rw [← u.z_zero]
    exact u.true_sep false false true (by decide)
  have ho : 0 < u.z false true 0 := by
    rw [← u.z_zero]
    exact (u.model h hw).order false 0
  obtain ⟨φ,hφ,ht⟩ := u.subroot true true 3
  obtain ⟨ψ,hψ,hj⟩ := extract u φ hφ false true 1
  obtain ⟨θ,hθ,hk⟩ := extract u (φ ∘ ψ) (hφ.comp hψ) false true 0
  let τ := (φ ∘ ψ) ∘ θ
  have hτ : StrictMono τ := (hφ.comp hψ).comp hθ
  have hx (i : Fin 10) (hi : 0 < i) :
      Tendsto (fun j ↦ ((u.s (τ j)).t i)⁻¹) atTop (𝓝 ((u.t i)⁻¹)) :=
    ((u.tend_t i).comp hτ.tendsto_atTop).inv₀ (u.nonneg 0 |>.trans_lt
      (u.strictMono hi)).ne'
  exact pass (hx 8 (by decide)) ((ht.comp (hψ.comp hθ).tendsto_atTop).inv₀ hr.ne')
    (hx 6 (by decide)) (hx 5 (by decide)) (hx 1 (by decide))
    ((hj.comp hθ.tendsto_atTop).inv₀ hn.ne') (hk.inv₀ ho.ne')
    (fun j ↦ reserve_extra (frame (u.s (τ j)).R ((u.repeats _).trans hd)))

end
end SPR.N9.TwinSlide
