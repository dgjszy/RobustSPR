import SPR.N8.TailPeak.Charge

/-!
# The largest charge ratio occurs at the constant term
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

theorem four {m : ℝ} (hm : P.e < m - 1) (hb : m ≤ 4) :
    P.bend m * P.charge 4 ≤ P.V 4 * P.cost m := by
  have hp : 0 < P.charge m := by unfold charge; linarith only [P.gp',hm,P.ℓp]
  have ht : 0 < P.charge 4 := by unfold charge; linarith only [P.gp',hm,hb,P.ℓp]
  have hh : P.V m < (3+m-2*P.e+2*P.ℓ)*P.charge m := by
    linarith only [P.v_bound hm,mul_pos (show 0 < 3-P.e by linarith only [hm,hb]) hp]
  have hi : P.V m*P.charge 4 ≤ P.V 4*P.charge m := by
    have h := mul_le_mul_of_nonneg_left hh.le (sub_nonneg.mpr hb)
    unfold V charge at h ⊢
    linarith only [h]
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_right hi
    (P.cost_pos (show 0 ≤ m by linarith only [hm,P.ep])).le,
    mul_le_mul_of_nonneg_right (P.pay hm) ht.le]

theorem allFour (i : Fin 5) (hv : 0 < P.V 4) (he : P.e < 3) :
    P.bend (4 - i.val) * P.charge 4 ≤ P.V 4 * P.cost (4 - i.val) := by
  rcases lt_or_ge 0 (P.bend (4-i.val)) with h|h
  · exact P.four (P.cap_pos h (index i)) (sub_le_self _ (Nat.cast_nonneg _))
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by
      unfold charge
      linarith only [P.gp',he,P.ℓp])).trans (mul_pos hv (P.cost_pos (index i))).le

end Point

end
end SPR.N8.TailPeak
