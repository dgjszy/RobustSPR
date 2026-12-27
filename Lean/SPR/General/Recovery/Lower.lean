import SPR.General.Recovery.Near
import SPR.General.Recovery.Null
import SPR.General.Recovery.Boundary
import SPR.General.Recovery.Finite

/-!
# A sharp sample lower bound for boxes with all coordinates free
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {S : Finset (Fin (n + 1))}

/-- Below this dimension bound even knowing the exact moving positions
does not identify the normalized box. The other box can be arbitrarily close. -/
theorem lower (hn : 2 ≤ n) (hs : K.Stable) (hm : ∀ i, K.lower i < K.upper i ↔ i ∈ S)
    (hk : 2 * m < n + S.card) (t : Fin m → ℝ) (ht : ∀ i, 0 < t i)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ J : RawBox n, J.Stable ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      dist (ends J) (ends K) < δ ∧ (∀ i, Same K J (t i)) ∧
        ¬ (∀ p, K.Projective p ↔ J.Projective p) := by
  have h₁ : 1 ≤ n := by omega
  choose f hf using fun i ↦ Frame.exists_fit h₁ hs (ht i)
  let A (i) := (f i).left n (t i)
  let B (i) := (f i).right n (t i)
  obtain ⟨u,hu,hb,he,h₀⟩ := invisible A B S hk
  let D := Metric.ball (ends K) δ ∩ {z | ∀ i, 0 < (f i).inside n (t i) z}
  have ho : IsOpen D := by
    apply Metric.isOpen_ball.inter
    rw [setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const ((f i).inside n (t i)).continuous_of_finiteDimensional
  have h : ends K ∈ D := ⟨Metric.mem_ball_self hd,fun i ↦ (hf i).1⟩
  obtain ⟨J,hj,hw,hx,hp,r,hr⟩ := near hs hm hu h₀ he ho h
  refine ⟨J,hj,hw,hp.1,?_,mt (exact_image hn hs).mp hx⟩
  intro i
  apply (f i).same h₁ (ht i) (hf i)
  refine ⟨hp.2 i,?_,?_⟩
  · rw [hr,map_add,map_smul,(hf i).2.1,show (f i).left n (t i) u = 0 from (hb i).1,
      smul_zero,zero_add]
  rw [hr,map_add,map_smul,(hf i).2.2,show (f i).right n (t i) u = 0 from (hb i).2,
    smul_zero,zero_add]

/-- On every full box the upper bound n+1 is attained. -/
theorem sharp (hn : 2 ≤ n) (hs : K.Stable) (hw : ∀ i, K.lower i < K.upper i) :
    (∃ t : Fin m → ℚ, (∀ i, 0 < t i) ∧
      ∀ J : RawBox n, J.Stable → (∀ i, J.lower i < J.upper i) →
        (∀ i, Same K J (t i)) → (∀ p, K.Projective p ↔ J.Projective p)) ↔ n < m := by
  constructor
  · rintro ⟨t,ht,h⟩
    by_contra! hh
    have hf (i) : K.lower i < K.upper i ↔ i ∈ (Finset.univ : Finset (Fin (n + 1))) :=
      iff_of_true (hw i) (Finset.mem_univ i)
    obtain ⟨J,hj,hw',_,ha,hb⟩ := lower hn hs hf (by simp; omega : 2 * m < _)
      (fun i ↦ (t i : ℝ)) (fun i ↦ by dsimp; exact_mod_cast ht i) zero_lt_one
    exact hb (h J hj (fun i ↦ (hw' i).mpr (Finset.mem_univ i)) ha)
  intro hh
  obtain ⟨s,hp,hf⟩ := sample hn hs
  let t (i : Fin m) := if h : i.val < n + 1 then s ⟨i.val,h⟩ else 1
  refine ⟨t,fun i ↦ ?_,fun J _ _ h ↦ ?_⟩
  · unfold t
    split
    · exact hp _
    exact one_pos
  apply ((hf J).mp ?_).projective
  intro i
  simpa only [t,dif_pos i.isLt,Fin.eta] using h ⟨i.val,by omega⟩

end
end SPR.General.Recovery
