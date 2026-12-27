import SPR.N9.SplitGain.Payment
import SPR.N9.SplitGain.Product

/-!
# Exact upper bound on the gap of the true second even root
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


variable (b : Pin L.D 2 true)

theorem charged :
    L.Y * (L.u - b.t) * (L.π - L.c) * (L.v - b.t) * L.s <
      (L.s - L.r) * (L.s - b.t) * L.price L.r * (L.v - L.a) := by
  have hv := sub_pos.mpr (L.bv b)
  have hs := sub_pos.mpr (L.bs b)
  have hp := L.price_pos L.rv
  have hm : (b.t - L.r) / b.t * L.s < L.s - L.r := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ b.pos]
    linarith only [mul_pos L.rp hs]
  have ht : L.price b.t * L.Λ b.t * (L.π - L.a) < L.price L.r * (L.v - L.a) := by
    refine (mul_lt_mul_of_pos_right (L.decay b) (sub_pos.mpr L.aπ)).trans ?_
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left L.lambda_cap hp
  apply lt_trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (L.payment b) hv) L.sp)
  have he := mul_lt_mul (mul_lt_mul_of_pos_right hm hs) ht.le
    (mul_pos (mul_pos (L.price_pos (L.bv b)) (L.Λ_pos (L.bk b))) (sub_pos.mpr L.aπ))
    (mul_pos (sub_pos.mpr L.rs) hs).le
  rw [fee]
  unfold price at he ⊢
  convert he using 1 <;> simp only [sub_eq_add_neg] <;> ac_rfl

theorem gap :
    (L.ξ - L.c) * L.s * (L.u - L.r) * (L.v - b.t) * (L.u - b.t) <
      L.r * (L.c - L.r) * (L.s - L.r) * (L.v - L.a) * (L.s - b.t) := by
  have h₀ := (div_lt_iff₀ (mul_pos L.rp (sub_pos.mpr L.rc))).mp L.floor
  rw [mul_comm (L.J L.r) (L.v - L.r)] at h₀
  change L.price L.r * (L.u - L.r) < _ at h₀
  have hu := sub_pos.mpr (L.bu b)
  have hπ := sub_pos.mpr L.cπ
  have hv := sub_pos.mpr (L.bv b)
  have ht := mul_lt_mul_of_pos_right h₀ (mul_pos (mul_pos (mul_pos hu hπ) hv) L.sp)
  have hc := mul_lt_mul_of_pos_left (L.charged b) (mul_pos L.rp (sub_pos.mpr L.rc))
  have hp := L.price_pos L.rv
  have hl := mul_lt_mul_of_pos_right (sub_lt_sub_right L.ξπ L.c)
    (mul_pos (mul_pos (mul_pos (mul_pos L.sp (sub_pos.mpr L.ru)) hv) hu) hp)
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [hl,ht,hc]

end Frame

end
end SPR.N9.SplitGain

