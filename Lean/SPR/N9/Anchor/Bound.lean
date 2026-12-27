import SPR.N9.Anchor.Six
import SPR.N9.Anchor.Scaled

/-!
# Retain the full initial width at the third row
-/

namespace SPR.N9.Anchor

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

private theorem F_bound :
    L.F.eval L.b / L.F.eval L.τ ≤ L.w L.a * L.w L.ξ := by
  have hg := L.munit L.bγ
  have hd := L.munit L.bδ
  have hr : Match (L.w L.ρ) (L.w L.a) :=
    ⟨L.wp (L.τa.trans L.aρ) (L.ρη.trans (L.ηξ.trans (L.ξπ.trans L.πb))),L.wm L.τa L.aρ⟩
  have hy : Match (L.w L.π) (L.w L.ξ) :=
    ⟨L.wp (L.τξ.trans L.ξπ) L.πb,L.wm L.τξ L.ξπ⟩
  rw [L.F_b,L.wm_eq L.ρ,L.wm_eq L.π,neg_mul_neg]
  simpa only [mul_one] using (((hr.mul hy).mul hg).mul hd).le

private theorem initial :
    L.F.eval L.τ / L.E.eval L.τ * (1 + L.gain) = L.gain := by
  rw [L.gain_eq,gain,div_mul_div_comm,mul_comm (L.E.eval L.τ),
    mul_div_mul_right _ _ L.Eτ.ne']

theorem discount : (1 - L.J) * (1 + L.odds) * (1 + L.gain) ≤ L.gain := by
  have hp := L.price_pos
  have hξ := L.wp L.τξ (L.ξπ.trans L.πb)
  have hw : L.E.eval L.τ ≤ L.E.eval L.b := L.valid.width_mono _ L.τp L.τb.le
  have hh : L.F.eval L.b / L.E.eval L.b ≤
      L.w L.a * L.w L.ξ * (L.F.eval L.τ / L.E.eval L.τ) := by
    calc
      _ ≤ L.F.eval L.b / L.E.eval L.τ := div_le_div_of_nonneg_left L.Fb.le L.Eτ hw
      _ = L.F.eval L.b / L.F.eval L.τ * (L.F.eval L.τ / L.E.eval L.τ) := by
        rw [div_mul_div_comm,mul_comm (L.F.eval L.τ),mul_div_mul_right _ _ L.Fτ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right L.F_bound (div_pos L.Fτ L.Eτ).le
  have hs := mul_le_mul_of_nonneg_left (L.third.trans hh) hp.le
  conv_rhs at hs => rw [← mul_assoc,← mul_assoc,L.w_price,one_mul]
  have hc : (1 - L.J) * (1 + L.odds) ≤ L.F.eval L.τ / L.E.eval L.τ := by
    apply le_of_mul_le_mul_left _ hξ
    rw [L.J_eq]
    convert hs using 1
    ac_rfl
  exact (mul_le_mul_of_nonneg_right hc (add_pos zero_lt_one L.gain_pos).le).trans L.initial.le

include L in
/-- Both estimates use the single value of Q at the first contact. -/
theorem exclude : False := by
  have hm := L.mp L.bu
  have hw := lower L.x_pos L.x_price L.expensive L.gain_pos hm (L.ml L.bu) L.second L.discount
  have hs := L.mp L.bs
  have hh := L.mp L.bh
  have hl := L.mp L.bl
  have hb := mul_lt_mul_of_pos_right hw (mul_pos hh hl)
  have he : L.odds * (1 + L.gain) * (L.m L.h * L.m L.l) =
      L.x * (L.α * (1 / L.m L.s) * L.κ) := by
    field_simp
    linear_combination L.price_identity
  rw [he] at hb
  apply hb.not_ge
  rw [mul_assoc L.x]
  exact mul_le_mul_of_nonneg_left L.upper L.x_pos.le

end Frame

end
end SPR.N9.Anchor

