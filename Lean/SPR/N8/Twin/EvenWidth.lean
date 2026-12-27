import SPR.N8.Twin.Ceiling
import SPR.N8.Twin.EvenCost

/-!
# The actual even width, including an endpoint at infinity
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

def e (i : ℕ) := P.E.coeff i/P.f

theorem en (i) : 0 ≤ P.e i := div_nonneg (P.ew.coeff i) P.fp.le

theorem uk : P.u < P.k := P.uv.trans P.vk
theorem bk : P.b < P.k := P.bx.trans P.xk
theorem ak : P.a < P.k := P.ax.trans P.xk

theorem paid : P.e 3 * P.k ^ 3 + P.e 4 * P.k ^ 4 < upper P.toLayout P.k := by
  have ht : P.E.coeff 3*P.k^3+P.E.coeff 4*P.k^4 ≤ P.E.eval P.k := by
    rw [eval_eq_sum_range' (show P.E.natDegree < 5 from Nat.lt_succ_of_le P.ew.degree)]
    norm_num [Finset.sum_range_succ]
    linarith only [P.ew.coeff 0,mul_nonneg (P.ew.coeff 1) P.kp.le,
      mul_nonneg (P.ew.coeff 2) (sq_nonneg P.k)]
  unfold e
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_lt_iff₀ P.fp,mul_comm _ P.f]
  exact ht.trans_lt P.ecost

theorem upper_bound :
    upper P.toLayout P.k ≤ (P.k - P.b) * (P.k - P.u) * (P.W - (P.k - P.c)) ^ 2 := by
  have hv := P.gj.trans P.jδ
  have h := compress (sub_pos.mpr P.bc) (sub_le_sub_left P.αb.le P.c)
    (sub_pos.mpr P.ck) (sub_lt_sub_right P.kg P.c) (sub_le_sub_right hv P.c) P.width.2.le
  rw [sub_add_sub_cancel,sub_add_sub_cancel,sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right] at h
  have h₁ := sub_pos.mpr (P.αb.trans P.bk)
  have h₂ := sub_pos.mpr P.kg
  have h₃ := sub_pos.mpr (P.kg.trans_le hv)
  have ha := mul_le_mul_of_nonneg_left (sub_le_sub_left (P.ui.trans P.iβ).le P.k)
    (mul_pos (mul_pos h₁ h₂) h₃).le
  have hb := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr P.uk.le)
  unfold upper
  rw [← neg_sub P.k P.α,← neg_sub P.k P.β]
  generalize P.k-P.α = a, P.k-P.β = b, P.g-P.k = g, P.δ-P.k = d,
    P.k-P.u = u, P.k-P.b = f, P.W-(P.k-P.c) = t at ha hb ⊢
  linarith only [ha,hb]

theorem width_charge :
    P.e 3 + P.e 4 * (5 * P.k + P.W) <
      ((P.k - P.b) * (P.k - P.u) * (P.W - (P.k - P.c)) ^ 2 / (P.k - P.a) ^ 4) * (5 * (P.k -
      P.a) + P.W) :=
  cost_bound (sub_pos.mpr P.ak) (sub_le_self _ P.ap.le) P.wp (P.en 3)
    (mul_pos (mul_pos (sub_pos.mpr P.bk) (sub_pos.mpr P.uk))
      (sq_pos_of_pos (sub_pos.mpr P.WK))) (P.paid.trans_le P.upper_bound)

end Data

end
end SPR.N8.Twin
