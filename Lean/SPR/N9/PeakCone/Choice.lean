import SPR.N9.PeakCone.Active

/-!
# The same budget selects a live index for either derivative test
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

namespace Peak
variable (P : Peak)

theorem choose (h : P.AtPeak) {x y : ℝ} (hx : 0 ≤ x) (hl : x ≤ P.l)
    (hy : P.a^2 < y) (hs : y ≤ ∑ i, P.r i*P.T i x) :
    ∃ j, P.live j ∧ y ≤ P.reward j P.l := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => P.T i x/P.fee (m i) P.l) Finset.univ_nonempty
  let z := P.T i x/P.fee (m i) P.l
  have hz : y ≤ z * ∑ j, P.r j*P.fee (m j) P.l := by
    rw [Finset.mul_sum]
    refine hs.trans (Finset.sum_le_sum fun j hj => ?_)
    rw [mul_left_comm z]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (P.fee_pos _ P.lp.le)).mp
      (hi j hj)) (P.r0 j)
  have zp := pos_of_mul_pos_left (((sq_nonneg _).trans_lt hy).trans_le hz)
    (Finset.sum_nonneg fun j _ => mul_nonneg (P.r0 j) (P.fee_pos _ P.lp.le).le)
  have ht := (div_pos_iff_of_pos_right (P.fee_pos (m i) P.lp.le)).mp zp
  obtain ⟨hm,hu⟩ := P.active hx hl ht
  refine ⟨m i,hm,hz.trans ?_⟩
  exact (mul_le_of_le_one_right zp.le h.budget).trans
    (div_le_div_of_nonneg_right hu (P.fee_pos _ P.lp.le).le)

theorem initial (h : P.AtPeak) : ∃ j, P.live j ∧ P.a^2 < P.reward j P.l := by
  obtain ⟨j,hj,hu⟩ := P.choose h (sub_nonneg.mpr P.δl) (sub_le_self _ P.δ0) P.U0 (P.paid h)
  exact ⟨j,hj,P.U0.trans_le hu⟩

theorem bounds (h : P.AtPeak) : P.Window := by
  obtain ⟨_,hm,hr⟩ := P.initial h
  exact P.window hm hr

end Peak

end
end SPR.N9.PeakCone
