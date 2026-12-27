import SPR.N9.Limit.Trap
import SPR.N9.Limit.Preserve

/-!
# Transfer actual selected root comparisons to the limiting face
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Run

variable (u : Run K b)

abbrev zsample (e v : Bool) (k : Fin 4) (j : ℕ) :=
  root (u.s j).R.ref.stable e v k

theorem subroot (e v : Bool) (k : Fin 4) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ u.zsample e v k (φ n)) atTop (𝓝 (u.z e v k)) := by
  let w (j : ℕ) := u.zsample e v k j + (u.s j).c
  have hw (j : ℕ) : w j ∈ interval u.base e k :=
    root_in_band u.base (u.s j).R.ref.stable (u.s j).hc.le (u.inside j).le
      (u.s j).hr.le (u.s j).cap (u.s j).ends e v k
  have hc : IsCompact (interval u.base e k) := isCompact_Icc
  obtain ⟨x,hx,φ,hφ,ht⟩ := hc.tendsto_subseq hw
  have h (p : ℝ[X]) : Tendsto (fun j ↦ p.eval (w (φ j))) atTop (𝓝 (p.eval x)) :=
    p.continuous.continuousAt.tendsto.comp ht
  have ha : Tendsto (fun j ↦ (edge (u.s (φ j)).J e v).eval (u.zsample e v k (φ j)))
      atTop (𝓝 ((u.A e v).eval (x-u.α))) := by
    cases v
    · simp only [Sample.ends,A,lower_end,taylor_eval,sub_add_cancel]
      exact h _
    simp only [Sample.ends,A,upper_end,eval_add,eval_mul,eval_C,taylor_eval,sub_add_cancel]
    cases e
    · exact (h _).add ((u.tend_r.comp hφ.tendsto_atTop).mul (h _))
    exact (h _).add (tendsto_const_nhds.mul (h _))
  have hz := tendsto_nhds_unique ha ((tendsto_const_nhds (x := (0:ℝ))).congr
    (fun j ↦ (root_eval (u.s (φ j)).R.ref.stable e v k).symm))
  have hu := u.center_unique e v k hz (by rwa [sub_add_cancel])
  refine ⟨φ,hφ,?_⟩
  rw [← hu]
  simpa only [Function.comp_def,w,add_sub_cancel_right] using
    ht.sub (u.tend_c.comp hφ.tendsto_atTop)

abbrev chosen (i : Fin 10) (e : Bool) (k : Fin 4) := u.z e (choice e (u.d.cell i)) k

theorem le_root (i : Fin 10) (e : Bool) (k : Fin 4) (hs : u.d.source i < level e k) :
    u.t i ≤ u.chosen i e k := by
  obtain ⟨φ,hφ,ht⟩ := u.subroot e (choice e (u.d.cell i)) k
  apply le_of_tendsto_of_tendsto ((u.tend_t i).comp hφ.tendsto_atTop) ht
  apply Eventually.of_forall
  intro j
  have hh := (u.s (φ j)).R.before ((u.s (φ j)).live i) e k (by rwa [u.repeats])
  rw [← u.repeats (φ j)]
  exact hh.le

theorem root_le (i : Fin 10) (e : Bool) (k : Fin 4) (hs : level e k ≤ u.d.source i) :
    u.chosen i e k ≤ u.t i := by
  obtain ⟨φ,hφ,ht⟩ := u.subroot e (choice e (u.d.cell i)) k
  apply le_of_tendsto_of_tendsto ht ((u.tend_t i).comp hφ.tendsto_atTop)
  apply Eventually.of_forall
  intro j
  have hh := (u.s (φ j)).R.after ((u.s (φ j)).live i) e k (by rwa [u.repeats])
  rw [← u.repeats (φ j)]
  exact hh.le

end Run
end
end SPR.N9.Limit

