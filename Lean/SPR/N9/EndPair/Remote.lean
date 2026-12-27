import SPR.N9.EndPair.Roots

/-!
# The exceptional first contact controls the affine remainder in both cases
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

theorem rem_after {x : ℝ} (hx : C.q ≤ x) (h : C.Lp.eval x < 0) :
    C.rem.eval x < 0 := by
  have hp (k : Fin 15) : C.rootAt k < x :=
    ((C.ordered.monotone (Fin.le_last k)).trans_lt C.lastQ).trans_le hx
  rw [C.rem_id,eval_mul,eval_nodeProduct] at h
  exact neg_of_mul_neg_right h
    (Finset.prod_nonneg fun k _ => (sub_pos.mpr (hp k)).le)


theorem remA : C.rem.eval C.α < 0 := by
  have hp (k : Fin 15) : C.α < C.rootAt k :=
    lt_of_lt_of_le (C.lower 0) (C.ordered.monotone (Fin.zero_le k))
  have hn : (∏ k, (C.α - C.rootAt k)) < 0 := by
    simp_rw [← neg_sub (C.rootAt _) C.α]
    rw [Finset.prod_neg,Finset.card_univ,Fintype.card_fin]
    norm_num
    exact Finset.prod_pos fun k _ => sub_pos.mpr (hp k)
  have h : 0 < C.Lp.eval C.α := C.signα
  rw [C.rem_id,eval_mul,eval_nodeProduct] at h
  exact neg_of_mul_pos_right h hn.le

theorem affine_eval (t : ℝ) :
    C.rem.eval t = C.rem.coeff 0 + C.rem.coeff 1 * t := by
  conv => lhs; rw [C.affine]
  simp

def far := -(C.rem.coeff 0) / C.rem.coeff 1

theorem before_far {x : ℝ} (h : 0 < C.rem.coeff 1) (hx : C.rem.eval x < 0) :
    x < C.far := by
  rw [C.affine_eval] at hx
  rw [far,lt_div_iff₀ h]
  linarith only [hx]

theorem beyond (h : 0 < C.rem.coeff 1) : C.z < C.far := by
  have ht : 0 < C.M.t 0 := by
    rcases C.M.init.eq_or_lt with ht|ht
    · have hh := C.falling ht.symm
      rw [C.slope] at hh
      exact (h.not_gt hh).elim
    exact ht
  have hz : C.z < C.x 0 :=
    (inv_lt_inv₀ (C.M.wp 1 (by decide) (by decide)) ht).mpr
      (C.M.right 0 1 (by cases C.late <;> decide) (by decide))
  exact hz.trans (C.before_far h (C.rem_after ((C.ql.trans C.lz).trans hz).le
    (by
      rw [C.kept (C.atPin 0 ht false (by cases C.late <;> decide)
        (by cases C.late <;> decide))]
      have hh := C.pin_sign 0 ht
      cases he : C.late <;> rw [he] at hh <;> exact hh)))

theorem far_vanish (h : 0 < C.rem.coeff 1) : C.Lp.eval C.far = 0 := by
  rw [C.rem_id,eval_mul,C.affine_eval,far,mul_div_cancel₀ _ h.ne',add_neg_cancel,mul_zero]

end Chart

end
end SPR.N9.EndPair
