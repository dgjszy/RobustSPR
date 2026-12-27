import SPR.N9.Separated.Balance

/-!
# A full real quartic on either limiting block

The local negative row is lifted by completing the actual denominator
coefficients, including both shared coordinates.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

/-- Pairing for a quartic vector against a quintic vector. -/
def localTest (a : Fin 6 → ℝ) (u : Fin 5 → ℝ) (t : ℝ) :=
  (u 0 - u 2 * t + u 4 * t^2) * (a 0 - a 2 * t + a 4 * t^2) +
    t * (u 1 - u 3 * t) * (a 1 - a 3 * t + a 5 * t^2)

/-- The only weak low vector is the zero vector. -/
def Hard (L : RawBox 5) : Prop :=
  ∀ u, (∀ a ∈ Icc L.lower L.upper, ∀ t : ℝ, 0 < t → 0 ≤ localTest a u t) → u = 0

def front (v : Vec) : Fin 5 → ℝ := fun i ↦ v ⟨i.val, by omega⟩

theorem extend {a : Fin 6 → ℝ} (ha : a ∈ Icc (low K).lower (low K).upper) :
    ∃ v ∈ Icc K.lower K.upper, left v = a := by
  let v : Vec := fun i ↦ if hi : i.val < 6 then a ⟨i.val,hi⟩ else K.lower i
  have h (i : Fin 10) : K.lower i ≤ v i ∧ v i ≤ K.upper i := by
    unfold v
    split
    next hi => exact ⟨ha.1 ⟨i.val,hi⟩, ha.2 ⟨i.val,hi⟩⟩
    exact ⟨le_rfl,K.ordered i⟩
  refine ⟨v, ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, ?_⟩
  funext i
  simp [left,v,i.isLt]

theorem at_limit (a u : Vec) (t : ℝ) :
    pair (shrink (0^2) a) (balance 0 u) t = localTest (left a) (front u) t := by
  change
    (1 * u 0 - 1 * u 2 * t + 1 * u 4 * t^2 - 0 * u 6 * t^3 + 0^3 * u 8 * t^4)*
      (1 * a 0 - 1 * a 2 * t + 1 * a 4 * t^2 - 0^2 * a 6 * t^3 + (0^2)^2 * a 8 * t^4) +
    t * (1 * u 1 - 1 * u 3 * t + 0 * u 5 * t^2 - 0^3 * u 7 * t^3 + 0^5 * u 9 * t^4)*
      (1 * a 1 - 1 * a 3 * t + 1 * a 5 * t^2 - 0^2 * a 7 * t^3 + (0^2)^2 * a 9 * t^4) =
    (u 0 - u 2 * t + u 4 * t^2) * (a 0 - a 2 * t + a 4 * t^2) +
      t * (u 1 - u 3 * t) * (a 1 - a 3 * t + a 5 * t^2)
  ring

theorem lost_limit (hh : Hard (low K)) {u : Vec} (hu : front u ≠ 0) : lost K 0 u := by
  by_contra hn
  apply hu
  apply hh
  intro a ha t ht
  obtain ⟨v,hv,rfl⟩ := extend ha
  rw [← at_limit]
  exact le_of_not_gt (fun h ↦ hn ⟨v,hv,t,ht,h⟩)

private theorem front_or_back {u : Vec} (hu : u ≠ 0) :
    front u ≠ 0 ∨ front (reverse u) ≠ 0 := by
  by_contra! h
  have hl (i : Fin 5) : front u i = 0 := congrFun h.1 i
  have hr (i : Fin 5) : front (reverse u) i = 0 := congrFun h.2 i
  apply hu
  funext i
  fin_cases i
  · exact hl 0
  · exact hl 1
  · exact hl 2
  · exact hl 3
  · exact hl 4
  · exact hr 4
  · exact hr 3
  · exact hr 2
  · exact hr 1
  · exact hr 0

theorem blocked (hl : Hard (low K)) (hr : Hard (low K.flip)) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 < s → ∀ u : Vec, ‖u‖ = 1 → lost K s u := by
  let U := {z : ℝ × Vec | lost K z.1 z.2 ∨ lost K.flip z.1 (reverse z.2)}
  have ho : IsOpen U := by
    have hc : Continuous fun z : ℝ × Vec ↦ (z.1, reverse z.2) := by
      unfold reverse
      fun_prop
    exact (lost_open K).union ((lost_open K.flip).preimage hc)
  have hv (v) (h : v ∈ Metric.sphere (0 : Vec) 1) : ((0 : ℝ), v) ∈ U := by
    have he : v ≠ 0 := by rintro rfl; simp at h
    rcases front_or_back he with h₁ | h₂
    · exact Or.inl (lost_limit hl h₁)
    · exact Or.inr (lost_limit hr h₂)
  have ht := tube (isCompact_sphere (0 : Vec) 1) ho hv
  filter_upwards [ht] with s h
  intro hs u hu
  rcases h u (by simpa [Metric.mem_sphere] using hu) with h₁ | h₂
  · exact h₁
  · exact turn hs h₂

end
end SPR.N9.Separated
