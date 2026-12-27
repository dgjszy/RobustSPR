import SPR.N9.PeakPlace.Ratio

/-!
# A single harmonic bound for the two left readings
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

namespace Place
variable (P : Place)

theorem L_left {z : ℝ} (hz : P.model.p < z) :
    P.L.val (P.left z) ≤ P.L.val P.t * q z 1 ^ 2 := by
  obtain ⟨hh,ht⟩ := P.left_bounds hz
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos P.tp)
  refine (P.scale hh.le ht.le).trans_eq ?_
  unfold left; ring

theorem S_left {z : ℝ} (hz : P.model.p < z) :
    P.S (P.left z) ≤ P.S P.t * P.model.cap z := by
  obtain ⟨hh,ht⟩ := P.left_bounds hz
  have hp := zero_lt_one.trans (P.model.p1.trans hz)
  have hτ : P.left z - P.τ ≤ (P.t-P.τ)*q z 1 := by
    rw [P.line hp P.τt]
    exact mul_le_mul_of_nonneg_left (qm hp (P.up P.τp P.τt).le) (sub_nonneg.mpr P.τt.le)
  have h₀ := P.hp.trans hh
  have h₁ : P.τ < P.left z :=
    P.τr.trans (P.rc.trans (P.cd.trans (P.dx.trans (P.xh.trans hh))))
  have h₂ := P.L.nn h₀.le
  have h₃ := mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr h₁.le) hτ 2)
    (P.L_left hz) h₂ (sq_nonneg _)
  have h₄ := add_le_add_left ht.le P.Λ
  have h₅ := P.Λp
  have h₆ := P.lp
  unfold Box.S
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))
    h₄ (by positivity) (by positivity)).trans_eq ?_
  rw [P.line hp P.xt,P.line hp P.yt,Model.cap]
  change _ = _ * (q z 1^4*q z (P.u P.y)^2*q z (P.u P.x)^2)
  ring

end Place
end
end SPR.N9.PeakPlace
