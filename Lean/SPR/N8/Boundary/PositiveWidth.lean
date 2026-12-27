import SPR.N8.Boundary.Layer
import SPR.N8.Boundary.Quotient

/-!
# The retained fraction cannot converge to zero

This argument works with the original columns on positive finite nodes.
The numerator tested against the positive masses has zero constant term.
No assertion about its strictness at the origin is needed.
-/

namespace SPR.N8.Shift

open Polynomial Set Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

variable {K : Box 8}

/-- A strictly positive divided pairing on the four actual corners
contradicts the nine positive masses. -/
theorem Layer.forbid_divided (s : Layer K) (h : s.witness.chart = .positive)
    {G M : ℝ[X]} (hG : G.natDegree ≤ 3) (hM : M.natDegree ≤ 3) {η : ℝ}
    (hp : ∀ u v y, y ∈ Icc (0 : ℝ) 1 → 0 < divided K G M η s.c s.r u v y) :
    False := by
  let w := s.witness
  let T := w.rows
  have hh := w.positive_chart h
  let f := assemble (X * G) (C η * M)
  have hd : f.natDegree ≤ 8 := degree_assemble_le_eight
    (natDegree_mul_le.trans (by rw [natDegree_X]; omega)) ((natDegree_C_mul_le ..).trans hM)
  have hrow (i : Fin 9) : 0 < Segment.pairing (T.denominator i) f (T.frequency i) := by
    obtain ⟨_, _, hc, _, _⟩ := T.corner_axes w.stable w.failed w.cert (hh.all_mem i)
    have ht : 0 < T.node i := (hh.physical_pos i).1
    have hmem : T.node i / (1 + T.node i) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    have aux (u v : Bool) (he : T.denominator i = parityCorner s.source u v) :
        0 < Segment.pairing (T.denominator i) f (T.frequency i) := by
      have hx := hp u v _ hmem
      rw [physical_divided K G M hG hM _ _ _ _ _ ht.le] at hx
      have hy := (div_pos_iff_of_pos_right (by positivity : 0 < (1+T.node i)^7)).mp hx
      rw [he, pairing_axes, evenAxis_parityCorner, oddAxis_parityCorner, s.even_end,
        s.odd_end, evenAxis_assemble', oddAxis_assemble', eval_mul, eval_X, eval_mul, eval_C]
      have hz := mul_pos ht hy
      unfold FiniteContactWitness.node at hz
      linarith only [hz]
    exact aux _ _ hc
  have hz := hh.physical_moment f hd
  exact (Finset.sum_pos (fun i _ ↦ mul_pos (hh.physical_pos i).2 (hrow i))
    Finset.univ_nonempty).ne' hz

/-- A convergent family of true interior certificates has strictly positive
retained even width at the maximal translation. -/
theorem retained_pos (w : Witness K) {ι : Type*} {l : Filter ι} [l.NeBot]
    {s : ι → Layer K} {θ : ℝ} (hc : Tendsto (fun i ↦ (s i).c) l (𝓝 (firstEven w.stable)))
    (hr : Tendsto (fun i ↦ (s i).r) l (𝓝 θ))
    (hchart : ∀ᶠ i in l, (s i).witness.chart = .positive) : 0 < θ := by
  have hθ := ge_of_tendsto hr (Eventually.of_forall fun i ↦ (s i).hr.le)
  refine hθ.lt_of_ne fun hz ↦ ?_
  subst θ
  let G := quotient w.stable
  let a := firstEven w.stable
  let M := odd K a false
  obtain ⟨η, _, hp⟩ := divided_at_limit w.stable w.failed w.cert
  have hev : ∀ᶠ i in l, ∀ u v y, y ∈ Icc (0 : ℝ) 1 →
      0 < divided K G M η (s i).c (s i).r u v y := by
    rw [eventually_all]
    intro u
    rw [eventually_all]
    intro v
    have ho := divided_open K G M η u v
    exact (hc.prodMk_nhds hr) (ho.mem_nhds (x := (a,0)) (hp u v))
  obtain ⟨i, hi, hi'⟩ := (hchart.and hev).exists
  exact (s i).forbid_divided hi (quotient_degree w.stable) (odd_degree K a false) hi'

end
end SPR.N8.Shift
