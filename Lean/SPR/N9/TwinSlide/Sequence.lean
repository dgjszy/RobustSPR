import SPR.N9.TwinSlide.Layout

/-!
# Refine an arbitrary subsequence without changing its limiting true root
-/
namespace SPR.N9.TwinSlide
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology
open Normal Across45 Ratio
variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

theorem extract (u : Run K b) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (e v : Bool) (k : Fin 4) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ u.zsample e v k (ψ (φ n))) atTop (𝓝 (u.z e v k)) := by
  let w (j : ℕ) := u.zsample e v k j + (u.s j).c
  have hw (j : ℕ) : w j ∈ interval u.base e k :=
    root_in_band u.base (u.s j).R.ref.stable (u.s j).hc.le (u.inside j).le
      (u.s j).hr.le (u.s j).cap (u.s j).ends e v k
  have hc : IsCompact (interval u.base e k) := isCompact_Icc
  obtain ⟨x,hx,φ,hφ,ht⟩ := hc.tendsto_subseq (fun j ↦ hw (ψ j))
  let τ := ψ ∘ φ
  have hτ : StrictMono τ := hψ.comp hφ
  have h (p : ℝ[X]) : Tendsto (fun j ↦ p.eval (w (τ j))) atTop (𝓝 (p.eval x)) :=
    p.continuous.continuousAt.tendsto.comp ht
  have ha : Tendsto (fun j ↦ (edge (u.s (τ j)).J e v).eval (u.zsample e v k (τ j)))
      atTop (𝓝 ((u.A e v).eval (x-u.α))) := by
    cases v
    · simp only [Sample.ends,Run.A,lower_end,taylor_eval,sub_add_cancel]
      exact h _
    simp only [Sample.ends,Run.A,upper_end,eval_add,eval_mul,eval_C,taylor_eval,sub_add_cancel]
    cases e
    · exact (h _).add ((u.tend_r.comp hτ.tendsto_atTop).mul (h _))
    exact (h _).add (tendsto_const_nhds.mul (h _))
  have hz := tendsto_nhds_unique ha ((tendsto_const_nhds (x := (0:ℝ))).congr
    (fun j ↦ (root_eval (u.s (τ j)).R.ref.stable e v k).symm))
  have hu := u.center_unique e v k hz (by rwa [sub_add_cancel])
  refine ⟨φ,hφ,?_⟩
  rw [← hu]
  simpa only [Function.comp_def,w,τ,add_sub_cancel_right] using
    ht.sub (u.tend_c.comp hτ.tendsto_atTop)

end
end SPR.N9.TwinSlide
