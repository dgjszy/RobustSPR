import SPR.N8.Inversion.Polynomial

/-!
# Reciprocal boxes at a fixed constant

A constant coefficient fixed at the inverse of the scale makes the
transformed leading coefficient one for the *whole* box. Each remaining
interval corresponds to one interval at the other end. The inverse
inclusion is essential to recover stability on the full transformed box.
-/

namespace SPR.N8.Inversion

open Polynomial SPR.General

noncomputable section

variable {K : Box 8} {r : ℝ}

/-- Reflect an endpoint vector, inserting the old leading coefficient. -/
def edge (r : ℝ) (v : Fin 8 → ℝ) (j : Fin 8) : ℝ :=
  if h : j.val = 0 then r else r * v ⟨8-j.val,by omega⟩

/-- Independent intervals after inversion at one scale common to the entire family. -/
def mate (K : Box 8) (hr : 0 < r) : Box 8 where
  lower := edge r K.lower
  upper := edge r K.upper
  ordered j := by
    unfold edge
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (K.ordered _) hr.le

private theorem edge_invol (hr : 0 < r) (v : Fin 8 → ℝ) (hv : v 0 = r⁻¹) :
    edge r⁻¹ (edge r v) = v := by
  funext j
  by_cases h : j.val = 0
  · have hj : j = 0 := Fin.ext h
    simp [hj,edge,hv]
  · have hn : 8 - j.val ≠ 0 := by omega
    have he : (⟨8-(8-j.val),by omega⟩ : Fin 8) = j := Fin.ext (by simp; omega)
    simp only [edge,dif_neg h,dif_neg hn,he]
    exact inv_mul_cancel_left₀ hr.ne' _

theorem mate_invol (hr : 0 < r) (hl : K.lower 0 = r⁻¹) (hu : K.upper 0 = r⁻¹) :
    mate (mate K hr) (inv_pos.mpr hr) = K := by
  cases K
  simp only [mate,edge_invol hr _ hl,edge_invol hr _ hu]

/-- Coefficientwise forward map, including the two end coefficients. -/
theorem member (hr : 0 < r) (hl : K.lower 0 = r⁻¹) (hu : K.upper 0 = r⁻¹)
    {a : ℝ[X]} (ha : K.Contains a) : (mate K hr).Contains (flip r a) := by
  have h := ha.2.2 0
  rw [hl,hu] at h
  have hz : a.coeff 0 = r⁻¹ := le_antisymm h.2 h.1
  have hd := degree_eq hr.ne' ha.2.1.le (by rw [hz]; exact inv_ne_zero hr.ne')
  refine ⟨?_,hd,?_⟩
  · rw [Monic,leadingCoeff,hd,coeff _ _ le_rfl]
    exact (congrArg (r * ·) hz).trans (mul_inv_cancel₀ hr.ne')
  · intro j
    rw [coeff _ _ j.isLt.le]
    change edge r K.lower j ≤ _ ∧ _ ≤ edge r K.upper j
    by_cases hj : j.val = 0
    · simp [edge,hj,coeff_top ha.1 ha.2.1]
    · have hx := ha.2.2 ⟨8-j.val,by omega⟩
      simp only [edge,dif_neg hj]
      exact ⟨mul_le_mul_of_nonneg_left hx.1 hr.le,mul_le_mul_of_nonneg_left hx.2 hr.le⟩

theorem inverse_member (hr : 0 < r) (hl : K.lower 0 = r⁻¹) (hu : K.upper 0 = r⁻¹)
    {a : ℝ[X]} (ha : (mate K hr).Contains a) : K.Contains (flip r⁻¹ a) := by
  have hm := member (inv_pos.mpr hr) (K := mate K hr)
    (by simp [mate,edge]) (by simp [mate,edge]) ha
  rwa [mate_invol hr hl hu] at hm

/-- All transformed members are stable by the exact inverse map. -/
theorem mate_stable (hr : 0 < r) (hl : K.lower 0 = r⁻¹) (hu : K.upper 0 = r⁻¹)
    (hs : K.Stable) : (mate K hr).Stable := by
  intro a ha
  have hm := inverse_member hr hl hu ha
  have h := stable hr.ne' hm.1 hm.2.1 (hs _ hm)
  have he := flip_invol (inv_ne_zero hr.ne') a
  rw [inv_inv] at he
  rwa [he] at h

end
end SPR.N8.Inversion
