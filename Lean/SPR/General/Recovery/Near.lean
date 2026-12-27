import SPR.General.Recovery.Form
import SPR.General.Lift.Exterior

/-!
# Small perturbations with the exact same frozen positions
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {S : Finset (Fin (n + 1))} {u : Ends n}

private def interior (B : RawBox n) (S : Finset (Fin (n + 1))) : Set (Ends n) :=
  {z | (∀ i, B.lower i < z.1 i ∧ z.2 i < B.upper i) ∧ (∀ i : S, z.1 i < z.2 i)}

private theorem open_interior (B : RawBox n) (S : Finset (Fin (n + 1))) :
    IsOpen (interior B S) := by
  unfold interior
  simp only [setOf_and,setOf_forall]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_lt continuous_const ((continuous_apply i).comp continuous_fst)).inter
      (isOpen_lt ((continuous_apply i).comp continuous_snd) continuous_const)
  exact isOpen_iInter_of_finite (fun i ↦ isOpen_lt ((continuous_apply i.val).comp continuous_fst)
    ((continuous_apply i.val).comp continuous_snd))

private theorem box_of_interior (B : RawBox n) (hb : B.Stable) {z : Ends n}
    (hz : z ∈ interior B S) (hf : ∀ i, i ∉ S → z.1 i = z.2 i) :
    ∃ J : RawBox n, ends J = z ∧ J.Stable ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) := by
  have hh (i) : z.1 i < z.2 i ↔ i ∈ S := by
    refine ⟨fun h ↦ Classical.byContradiction fun hi ↦ h.ne (hf i hi),fun h ↦ hz.2 ⟨i,h⟩⟩
  let J : RawBox n := {
    lower := z.1
    upper := z.2
    positive i := (B.positive i).trans (hz.1 i).1
    ordered i := by
      by_cases hi : i ∈ S
      · exact ((hh i).mpr hi).le
      exact (hf i hi).le }
  refine ⟨J,rfl,?_,hh⟩
  intro a ha
  exact hb a ⟨ha.1,fun i ↦ ⟨(hz.1 i).1.le.trans (ha.2 i).1,
    (ha.2 i).2.trans (hz.1 i).2.le⟩⟩

private theorem distinct {J : RawBox n} (hu : u ≠ 0) (h₀ : u.1 0 = 0)
    {r : ℝ} (hr : 0 < r) (hj : ends J = ends K + r • u) : ¬ Scaled K J := by
  rintro ⟨c,hc,h⟩
  have hj₀ : J.lower 0 = K.lower 0 + r * u.1 0 := congrArg (fun z ↦ z.1 0) hj
  rw [(h 0).1,h₀,mul_zero,add_zero] at hj₀
  have he : c = 1 := mul_right_cancel₀ (K.positive 0).ne' (by rw [one_mul,hj₀])
  have he' : ends J = ends K := by
    subst c
    exact Prod.ext (funext fun i ↦ by simpa using! (h i).1)
      (funext fun i ↦ by simpa using! (h i).2)
  rw [he'] at hj
  exact hu ((smul_eq_zero.mp (add_eq_left.mp hj.symm)).resolve_left hr.ne')

/-- Move in any nonzero endpoint direction that preserves the normalization
and the frozen entries, meeting any other open conditions at the same time. -/
theorem near (hs : K.Stable) (hm : ∀ i, K.lower i < K.upper i ↔ i ∈ S)
    (hu : u ≠ 0) (h₀ : u.1 0 = 0) (hf : ∀ i, i ∉ S → u.1 i = u.2 i)
    {D : Set (Ends n)} (ho : IsOpen D) (hd : ends K ∈ D) :
    ∃ J : RawBox n, J.Stable ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      ¬ Scaled K J ∧ ends J ∈ D ∧ ∃ r : ℝ, ends J = ends K + r • u := by
  obtain ⟨B,hb,hh⟩ := K.outer hs
  let f (r : ℝ) := ends K + r • u
  have hc : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have he : f 0 = ends K := by simp [f]
  have h : f 0 ∈ interior B S ∩ D := by
    rw [he]
    exact ⟨⟨hh,fun i ↦ (hm i.val).mpr i.property⟩,hd⟩
  obtain ⟨d,hp,hr⟩ := Metric.isOpen_iff.mp
    (((open_interior B S).inter ho).preimage hc) 0 h
  obtain ⟨r,h₁,h₂⟩ := exists_between hp
  have hv : f r ∈ interior B S ∩ D := hr (show r ∈ Metric.ball (0 : ℝ) d by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos h₁] using h₂)
  have hx (i) (hi : i ∉ S) : (f r).1 i = (f r).2 i := by
    have heq := (K.ordered i).eq_or_lt.resolve_right (mt (hm i).mp hi)
    change K.lower i + r * u.1 i = K.upper i + r * u.2 i
    rw [heq,hf i hi]
  obtain ⟨J,hj,hs',hm'⟩ := box_of_interior B hb hv.1 hx
  exact ⟨J,hs',hm',distinct hu h₀ h₁ hj,hj.symm ▸ hv.2,r,hj⟩

end
end SPR.General.Recovery
