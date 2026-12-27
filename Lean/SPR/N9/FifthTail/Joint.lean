import SPR.N9.FifthTail.Roots
import SPR.N9.FifthTail.Estimate

/-!
# Three costs of the same late point, after removing the true gains

The first two inequalities use the physical width alone. The remaining
inequalities use the actual fifth value and its derivative.
-/
namespace SPR.N9.SixValues.Rows
noncomputable section
open Polynomial Shift FourValues FifthTail

variable {D : Data} (R : Rows D)

/-- Coordinates for the product bound start at the actual first upper root. -/
def originH := D.z false true 0

theorem front_a : R.a.t < D.z false true 1 :=
  (R.second.before true true 0 (by decide) (by decide)).trans
    (R.ok.bands true true false true 0 1 (by decide))

include R in
theorem first_weak : D.z false false 1 < D.w 4 :=
  R.ok.after false false 1 4 (by decide) (by decide) (by decide) (by decide)

theorem second_weak : D.z false false 2 < R.v.t :=
  R.fifth.after false false 2 (by decide) (by decide)

/-- The late price can be tested at any known upper bound for the last
lower root. It need not be a contact or a weak root. -/
structure Required (k t : ℝ) : Prop where
  sum : R.a.t + R.x.t + k < D.w 4 + R.v.t + t
  prod : (R.a.t - originH (D := D)) * (R.x.t - originH (D := D)) *
      (k - originH (D := D)) <
    (D.w 4 - originH (D := D)) * (R.v.t - originH (D := D)) * (t - originH (D := D))
  value : (D.W false).eval t * R.strip k R.v.t < R.jv.y * R.strip k t
  support : ∀ p : ℕ, Adjacent.cost (t / R.v.t) R.jv.y (R.v.t * R.jv.d) p *
    R.strip k R.v.t < R.jv.y * R.strip k t

theorem first_two {t k : ℝ} (ht : D.z false false 3 ≤ t)
    (hv : R.v.t < k) (hk : k < D.z false true 3) :
    R.a.t + R.x.t + k < D.w 4 + R.v.t + t ∧
    (R.a.t - originH (D := D)) * (R.x.t - originH (D := D)) * (k - originH (D := D)) <
    (D.w 4 - originH (D := D)) * (R.v.t - originH (D := D)) * (t - originH (D := D)) := by
  let A := R.ok.physical false
  have h₁ : R.a.t < A.π := R.front_a
  have h₂ : R.x.t < A.γ := R.x_root
  have h₃ : k < A.δ := hk
  have h₄ : A.i < D.w 4 := R.first_weak
  have h₅ : A.k < R.v.t := R.second_weak
  have h₆ : A.n ≤ t := ht
  refine ⟨by linarith only [h₁, h₂, h₃, h₄, h₅, h₆, A.shift_sum], ?_⟩
  have ha : A.ρ < R.a.t := R.root_τ.trans R.τa
  have hx : A.ρ < R.v.t := ha.trans (R.ab.trans (R.bw.trans R.wv))
  have hlo := mul_lt_mul (sub_lt_sub_right h₁ A.ρ) (sub_lt_sub_right h₂ A.ρ).le
    (sub_pos.mpr (hx.trans R.vx)) (sub_pos.mpr A.rp).le
  have hi := sub_pos.mpr ((hx.trans R.vx).trans h₂)
  have hl := mul_lt_mul hlo (sub_lt_sub_right h₃ A.ρ).le
    (sub_pos.mpr (hx.trans hv)) (mul_pos (sub_pos.mpr A.rp) hi).le
  have hu := sub_pos.mpr (A.rp.trans A.pi)
  have hj := mul_le_mul (sub_le_sub_right h₄.le A.ρ) (sub_le_sub_right h₅.le A.ρ)
    (sub_pos.mpr ((A.rp.trans A.pi).trans A.ik)).le
    (sub_pos.mpr ((A.rp.trans A.pi).trans h₄)).le
  exact (hl.trans A.shift_product).trans_le (mul_le_mul hj (sub_le_sub_right h₆ A.ρ)
    (sub_pos.mpr ((A.rp.trans A.pi).trans (A.id'.trans A.dn))).le
    (mul_pos (hu.trans (sub_lt_sub_right h₄ _)) (sub_pos.mpr hx)).le)

theorem required {rev : Bool} (hm : MonicChart D rev) {t k : ℝ}
    (ht : D.z false false 3 ≤ t) (hv : R.v.t < k) (hk : k < D.z false true 3) :
    R.Required k t :=
  ⟨(R.first_two ht hv hk).1, (R.first_two ht hv hk).2,
    R.strict_width ht hv hk, R.strict_transfer hm ht hv hk⟩

theorem final_width {rev : Bool} (hm : MonicChart D rev) :
    R.Required (D.w 6) R.q.t :=
  R.required hm R.root_q.le (R.fifth.right 6 (by decide) (by decide)) R.h_root

end
end SPR.N9.SixValues.Rows
