import SPR.N8.Chord445.Lengths

/-!
# One first-contact inequality on the signed projection
-/

namespace SPR.N8.Chord445

noncomputable section

open Scale44 Shared44 Projection445 Lower445 Window445 Hermite445

variable {B : Reading} (H : Origin B count) (L : End B)

theorem late_pos (C : Reading) : 0 < (1-C.profile.M)*(1-C.profile.n) :=
  mul_pos (sub_pos.mpr C.profile.M1) (sub_pos.mpr (C.profile.nM.trans C.profile.M1))

include H L

theorem remove :
    B.R^4 * B.G.a * (1-B.G.w+ε*B.profile.r) ≤
    (B.P.x-B.P.a)^2*(1+B.profile.χ)*B.L.val B.P.a * ((1-B.profile.M)*(1-B.profile.n)) := by
  have ha := sub_pos.mpr B.P.ra
  have hs := sub_pos.mpr (B.P.ab.trans B.P.bs)
  have hl := sub_pos.mpr (B.P.ra.trans (B.P.aw.trans B.P.wl))
  have hj := sub_pos.mpr (B.P.ra.trans (B.P.aw.trans B.P.wj))
  have h₁ := mul_le_mul_of_nonneg_left (ratio_w H) (mul_pos (mul_pos ha hs)
    (mul_pos hl hj)).le
  have h₂ := mul_le_mul_of_nonneg_left (ratio_a B) (mul_nonneg
    (sq_nonneg (B.P.x-B.P.a)) (B.L.nn B.P.ap.le))
  have hu : (B.P.s-B.P.a)*(B.R*(1-B.G.w+ε*B.profile.r))*(B.P.l-B.P.r)*(B.P.j-B.P.r) ≤
      (B.P.x-B.P.a)^2*(1+B.profile.χ)*B.L.val B.P.a := by
    apply le_of_mul_le_mul_left _ ha
    linear_combination h₁ + transfer H L + h₂
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (late_pos B).le)
  rw [mul_mul_mul_comm _ _ (1-B.profile.M), late_j, mul_assoc _ (B.P.l-B.P.r),late_l,← B.a]
  exact le_of_eq (by ring)

theorem scaled :
    B.R^2 * B.G.a * (1-B.G.w+ε*B.profile.r) * (1-B.profile.κ)^2 ≤
    (B.G.a+B.G.z*B.profile.κ)^2*(1+B.profile.χ)*B.L.val B.P.a *
      ((1-B.profile.M)*(1-B.profile.n)) := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos B.rp)
  have he := mul_le_mul_of_nonneg_right (remove H L) (sq_nonneg (1-B.profile.κ))
  rw [mul_right_comm _ ((1-B.profile.M)*_),mul_right_comm _ (B.L.val B.P.a),
    mul_right_comm _ (1+B.profile.χ),← mul_pow,left,mul_pow] at he
  linarith only [he]

theorem price :
    B.profile.σ * B.G.a * (1-B.G.w+ε*B.profile.r) * (1-B.profile.κ)^2 ≤
    (B.G.a+B.G.z*B.profile.κ)^2*(1+B.profile.χ)*(B.Q.f (-B.G.a)*B.profile.V) *
      ((1-B.profile.M)*(1-B.profile.n)) := by
  have hh := scaled H L
  rw [Limits445.width_at] at hh
  change (B.R^2/B.L.val B.P.s*B.profile.V) * _ * _ * _ ≤ _
  have hp := B.pos
  have hv := B.profile.Vp
  field_simp
  linarith only [hh]

end
end SPR.N8.Chord445
