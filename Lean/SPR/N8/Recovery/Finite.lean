import SPR.N8.Recovery.Compact

/-!
# Simultaneous limits of the actual nine nodes

Selection is in a product of nine closed intervals, with no separation
constraint. Once the eighth coefficient is strictly positive there is
no loss at infinity and the original physical nodes converge.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter Set SPR.General
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

/-- Pass to a subsequence without modifying the base or the limiting box. -/
def subrun {φ : ℕ → ℕ} (h : StrictMono φ) : Run K where
  base := u.base
  positive := u.positive
  s := u.s ∘ φ
  chart i := u.chart (φ i)
  cuts := u.cuts
  repeated i := u.repeated (φ i)
  increasing := u.increasing.comp h
  inside i := u.inside (φ i)
  tend_c := u.tend_c.comp h.tendsto_atTop
  θ := u.θ
  retained := u.retained
  tend_r := u.tend_r.comp h.tendsto_atTop
  b := u.b
  unit := u.unit
  tend_b := u.tend_b.comp h.tendsto_atTop

theorem select_compact :
    ∃ φ : ℕ → ℕ, ∃ h : StrictMono φ, ∃ z : Fin 9 → ℝ,
      ∀ j, z j ∈ Icc (0 : ℝ) 1 ∧
        Tendsto (fun n ↦ (u.subrun h).compact n j) atTop (𝓝 (z j)) := by
  have hm (n : ℕ) : u.compact n ∈ Icc (0 : Fin 9 → ℝ) 1 :=
    ⟨fun j ↦ (u.compact_mem n j).1,fun j ↦ (u.compact_mem n j).2.le⟩
  obtain ⟨z,hz,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq hm
  exact ⟨φ,hφ,z,fun j ↦ ⟨⟨hz.1 j,hz.2 j⟩,tendsto_pi_nhds.mp ha j⟩⟩

theorem physical_limit {y : ℝ} {j : Fin 9} (hp : 0 < u.top) (hy : y ≤ 1)
    (hl : Tendsto (fun n ↦ u.compact n j) atTop (𝓝 y)) :
    Tendsto (fun n ↦ u.point n j) atTop (𝓝 (y/(1-y))) := by
  have ht : y < 1 := hy.lt_of_ne (by
    intro hh
    subst y
    exact hp.ne' (u.loss_of_escape hl))
  apply (hl.div (tendsto_const_nhds.sub hl) (sub_pos.mpr ht).ne').congr'
  filter_upwards with n
  change u.compact n j / (1-u.compact n j) = u.point n j
  rw [div_eq_iff (sub_pos.mpr (u.compact_mem n j).2).ne']
  have h := u.point_pos n j
  unfold compact
  field_simp
  ring

/-- No hypothesis on either endpoint of the moving node set is needed. -/
theorem select_finite (hp : 0 < u.top) :
    ∃ φ : ℕ → ℕ, ∃ h : StrictMono φ, ∃ x : Fin 9 → ℝ,
      ∀ j, Tendsto (fun n ↦ (u.subrun h).point n j) atTop (𝓝 (x j)) := by
  obtain ⟨φ,h,z,hz⟩ := u.select_compact
  exact ⟨φ,h,fun j ↦ z j / (1-z j),fun j ↦
    (u.subrun h).physical_limit hp (hz j).1.2 (hz j).2⟩

end
end SPR.N8.Shift.Run
