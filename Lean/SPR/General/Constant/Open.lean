import SPR.General.Witness.Frontier

/-!
# Opening arbitrary additional positions while preserving success
-/

namespace SPR.General.Constant

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- Add an upper increment on the specified positions. All old members
are retained, as are any old universal tests against the original box. -/
theorem enlarge (hs : K.Stable) (hg : K.Solved) (S : Finset (Fin (n + 1)))
    (hm : ∀ i, K.lower i < K.upper i → i ∈ S) :
    ∃ J : RawBox n, J.Stable ∧ J.Solved ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      ∀ a, K.Contains a → J.Contains a := by
  obtain ⟨r,hr,hh⟩ := K.upper_room hs
  let d (t : ℝ) := min r |t|
  have h₀ t : 0 ≤ d t := le_min hr.le (abs_nonneg t)
  let J (t : ℝ) : RawBox n :=
    { lower := K.lower
      upper := fun i ↦ if i ∈ S then K.upper i + d t else K.upper i
      positive := K.positive
      ordered := fun i ↦ by split <;> linarith [K.ordered i,h₀ t] }
  have hs' (t) : (J t).Stable := by
    apply (J t).stable_iff_chart.mpr
    intro x hx
    apply hh x hx.1
    intro i
    have hi := hx.2 i
    simp only [J] at hi
    have hd : d t ≤ r := min_le_left _ _
    split at hi <;> linarith
  have hu : Continuous (fun t ↦ (J t).upper) := by
    apply continuous_pi
    intro i
    by_cases he : i ∈ S <;> simp only [J,d,he,if_true,if_false] <;> fun_prop
  have hop := Witness.open_success hs' continuous_const hu
  have he : J 0 = K := by
    simp [J,d,min_eq_right hr.le]
  have hz : (J 0).Solved := he.symm ▸ hg
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hop 0 hz
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have hdt : 0 < d t := lt_min hr (abs_pos.mpr ht.ne')
  have hm' : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact half_lt_self hε
  refine ⟨J t,hs' _,hball hm',fun i ↦ ?_,fun a ha ↦ ⟨ha.1,fun i ↦ ⟨(ha.2 i).1,?_⟩⟩⟩
  · by_cases hi : i ∈ S
    · have hw := lt_add_of_le_of_pos (K.ordered i) hdt
      simp [J,hi,hw]
    have hw : ¬ K.lower i < K.upper i := fun h ↦ hi (hm i h)
    simp [J,hi,hw]
  simp only [J]
  split <;> linarith [(ha.2 i).2]

end
end SPR.General.Constant
