import SPR.General.Lift.Even
import SPR.General.Success.Bounds

/-!
# Strict lower degree for positive orders through three
-/

namespace SPR.N4.Proper

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound
open scoped Topology

variable {K : RawBox 4} {a b : ℝ[X]}

theorem one {L : RawBox 1} (hs : L.Stable) :
    ∃ b : ℝ[X], b.natDegree + 1 = 1 ∧ ∀ a, L.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  refine ⟨1,by simp,fun a ha ↦ (Segment.frequencySPR_iff_pairing_pos (hs _ ha)).mpr ?_⟩
  intro w
  have h₂ : a.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.1]; decide)
  rw [pairing_sum ha.1.le (by simp : (1 : ℝ[X]).natDegree ≤ 1)]
  norm_num [Finset.sum_range_succ,pairingCoeff_sum,coeff_one,h₂]
  exact L.coeff_pos ha 0

theorem two {L : RawBox 2} (hs : L.Stable) :
    ∃ b : ℝ[X], b.natDegree + 1 = 2 ∧ ∀ a, L.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  have hu := (L.positive 2).trans_le (L.ordered 2)
  obtain ⟨e,he,hh⟩ := exists_between (div_pos (L.positive 1) hu)
  let f := C e + X
  have hd : f.natDegree = 1 := by unfold f; compute_degree!
  refine ⟨f,by omega,fun a ha ↦ (Segment.frequencySPR_iff_pairing_pos (hs _ ha)).mpr ?_⟩
  intro w
  have h₃ : a.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.1]; decide)
  have h₄ : a.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.1]; decide)
  have hl : 0 < a.coeff 1 - e * a.coeff 2 := sub_pos.mpr
    ((mul_le_mul_of_nonneg_left (ha.2 2).2 he.le).trans_lt
      (((lt_div_iff₀ hu).mp hh).trans_le (ha.2 1).1))
  have hx : Segment.pairing a f w = e * a.coeff 0 + (a.coeff 1 - e * a.coeff 2) * w^2 := by
    rw [pairing_sum ha.1.le (hd.trans_le (by decide : 1 ≤ 2))]
    norm_num [Finset.sum_range_succ,pairingCoeff_sum,f,h₃,h₄,coeff_X]
    ring_nf
    simp
  rw [hx]
  exact add_pos_of_pos_of_nonneg (mul_pos he (L.coeff_pos ha 0)) (mul_nonneg hl.le (sq_nonneg w))

theorem three {L : RawBox 3} (hs : L.Stable) :
    ∃ b : ℝ[X], b.natDegree + 1 = 3 ∧ ∀ a, L.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  have hu (i) := (L.positive i).trans_le (L.ordered i)
  have hh : L.upper 0 * L.upper 3 < L.lower 1 * L.lower 2 :=
    L.four_coefficient hs 1 le_rfl (by decide)
  have hg : L.upper 0 / L.lower 1 < L.lower 2 / L.upper 3 :=
    (div_lt_div_iff₀ (L.positive 1) (hu 3)).mpr (by rw [mul_comm (L.lower 2)]; exact hh)
  obtain ⟨r,h₁,h₂⟩ := exists_between hg
  have hr := (div_pos (hu 0) (L.positive 1)).trans h₁
  have hp := sub_pos.mpr ((div_lt_iff₀ (L.positive 1)).mp h₁)
  obtain ⟨e,he,ht⟩ := exists_between (div_pos hp (hu 2))
  let f := C e + C r * X + X^2
  have hd : f.natDegree = 2 := by unfold f; compute_degree!
  refine ⟨f,by omega,fun a ha ↦ (Segment.frequencySPR_iff_pairing_pos (hs _ ha)).mpr ?_⟩
  intro w
  have h₄ : a.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.1]; decide)
  have h₅ : a.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.1]; decide)
  have h₆ : a.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [ha.1]; decide)
  have hlow : 0 < r * a.coeff 1 - a.coeff 0 - e * a.coeff 2 := by
    have hA : L.lower 1 ≤ a.coeff 1 := (ha.2 1).1
    have hB : a.coeff 2 ≤ L.upper 2 := (ha.2 2).2
    have hC : a.coeff 0 ≤ L.upper 0 := (ha.2 0).2
    linarith only [(lt_div_iff₀ (hu 2)).mp ht,hC,mul_le_mul_of_nonneg_left hA hr.le,
      mul_le_mul_of_nonneg_left hB he.le]
  have hhigh : 0 < a.coeff 2 - r * a.coeff 3 := sub_pos.mpr
    ((mul_le_mul_of_nonneg_left (ha.2 3).2 hr.le).trans_lt
      (((lt_div_iff₀ (hu 3)).mp h₂).trans_le (ha.2 2).1))
  have hsum : Segment.pairing a f w = e * a.coeff 0 +
      (r * a.coeff 1 - a.coeff 0 - e * a.coeff 2) * w^2 + (a.coeff 2 - r * a.coeff 3) * w^4 := by
    rw [pairing_sum ha.1.le (hd.trans_le (by decide : 2 ≤ 3))]
    norm_num [Finset.sum_range_succ,pairingCoeff_sum,f,h₄,h₅,h₆,coeff_X,coeff_X_pow]
    ring
  have h₀ : 0 < a.coeff 0 := L.coeff_pos ha 0
  rw [hsum]
  positivity

end
end SPR.N4.Proper
