import SPR.N9.FreeBounds.Rules
import SPR.N9.FreeCalc.Axes

/-!
# Completion of the square and the displacement product at a common endpoint
-/

noncomputable section
namespace SPR.N9.FreeCells
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)
open FreeBounds
variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range} {p : Gaps} {a : Axes}

theorem move_square {K : ℝ} (h : t.κ ≤ K) :
    (2 * t.ω + K) ^ 2 ≤ K ^ 2 + 4 * K := by
  have hp : 0 ≤ 1 - t.ω := by linarith only [t.ω_half]
  linarith only [t.ω_sq,mul_le_mul_of_nonneg_right h hp]

theorem move_cap {K : ℕ} (h : t.κ ≤ val K) :
    t.ω ≤ val ((rootU (sqU K + 4 * K) - K) / 2 + 1) := by
  have he : (2 * t.ω + val K) ^ 2 ≤ val (sqU K + 4 * K) := by
    refine (move_square h).trans (addU (sqH le_rfl (nn _)) ?_)
    norm_num [times]
  have hr := (Real.le_sqrt_of_sq_le he).trans (SingleEnclosure.rootH le_rfl)
  refine le_trans ?_ (cutU 2 _ (by decide))
  norm_num only [Nat.cast_ofNat]
  have hx := diff_upper (le_refl (val (rootU (sqU K + 4 * K)))) (le_refl (val K))
  linarith only [hx,hr]

theorem move_product (t : FreeUnit.Chart) :
    t.ω ^ 2 * (t.n + t.κ * (1 + t.k / (t.n - t.ξ))) ≤ t.κ * t.H * (t.k - t.ξ) := by
  have hp := sub_pos.mpr ((t.ξπ.trans (t.πi.trans (t.io.trans t.ko))).trans t.kn)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc (t.ω ^ 2),add_mul (t.n), mul_assoc t.κ, add_mul, one_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [t.ω_product]

theorem move_incr {K : ℝ} (h : t.κ ≤ K) :
    t.ω ^ 2 * (t.n + K * (1 + t.k / (t.n - t.ξ))) ≤ K * t.H * (t.k - t.ξ) := by
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h t.np.le)
    (sq_nonneg t.ω)
  apply le_of_mul_le_mul_left _ t.κp
  linarith only [ht,mul_le_mul_of_nonneg_left (move_product t) (t.κp.le.trans h)]


end SPR.N9.FreeCells
end
