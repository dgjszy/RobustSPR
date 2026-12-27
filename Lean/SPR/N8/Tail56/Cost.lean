import SPR.N8.Tail56.Value

/-!
# The interpolation cost in physical coordinates
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Meter

variable (T : Meter)

theorem cost (hc : 0 < T.c) {ζ Z d : ℝ} (hζ : 0 < ζ)
    (hz : 0 < Z) (ht : Z < T.χ * (ζ * T.gap))
    (hd : ζ * (T.m - T.Ω) < Z)
    (he : T.m * (d - ζ) ≤ (T.n - 2) * (Z - ζ * (T.m - T.Ω))) :
    2 * T.c * Z * d - T.d * Z ^ 2 / T.m < T.weight * ζ * (ζ * T.gap) := by
  let a := Z/(T.z*(ζ*T.gap))
  have h₁ := T.zp
  have h₂ := T.gp
  have ha : 0 < a := by unfold a; positivity
  have hb : a < 1 := (div_lt_one (by positivity)).mpr
    (ht.trans (mul_lt_mul_of_pos_right T.cz (mul_pos hζ h₂)))
  have hh : ζ*T.p*(1-T.z-T.l*(1-a*T.z)) = Z-ζ*(T.m-T.Ω) := by
    have := T.ph
    unfold a l
    field_simp
    rw [gap]
    linarith only [congrArg (fun t => t*ζ) T.zeq]
  have hg := pos_of_mul_pos_right (hh.trans_gt (sub_pos.mpr hd)) (mul_pos hζ T.ph).le
  have hp := T.price hc ha hb hg
  have hv : T.z*ζ*(ζ*T.gap)*T.value a =
      T.z*T.weight*ζ*(ζ*T.gap)-2*T.z*T.c*Z*ζ+
        2*T.c*(2-T.n)*Z*ζ*(1-T.z-T.l*(1-a*T.z))+T.d*Z^2/T.p := by
    have := T.ph
    unfold value a l
    field_simp
  have hj := mul_pos (mul_pos (mul_pos h₁ hζ) (mul_pos hζ h₂)) hp
  rw [hv] at hj
  have hh' := mul_pos T.ph hj
  rw [mul_add,mul_div_cancel₀ _ T.ph.ne'] at hh'
  apply lt_of_mul_lt_mul_left _ T.mh.le
  rw [mul_sub,mul_div_cancel₀ _ T.mh.ne']
  rw [← hh] at he
  linarith only [hh',mul_le_mul_of_nonneg_left he (mul_pos hc hz).le,
    congrArg (fun t => t*T.weight*ζ*(ζ*T.gap)) T.zeq,
    congrArg (fun t => t*T.c*Z*ζ) T.zeq]

end Meter

end
end SPR.N8.Tail56
