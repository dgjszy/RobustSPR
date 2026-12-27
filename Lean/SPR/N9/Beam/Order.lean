import SPR.N9.Beam.View

/-!
# Strict order in the projective chart
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


variable {x y : ℝ}

theorem loc_pos (hx : P.L.a < x) : 0 < P.loc x :=
  div_pos (sub_pos.mpr hx) (mul_pos P.pp (sub_pos.mpr (P.L.ra.trans hx)))

theorem loc_mono (hx : P.L.r < x) (hy : x < y) : P.loc x < P.loc y := by
  rw [loc,loc,div_lt_div_iff₀ (mul_pos P.pp (sub_pos.mpr hx))
    (mul_pos P.pp (sub_pos.mpr (hx.trans hy)))]
  linarith only [mul_pos P.pp (mul_pos (sub_pos.mpr hy) (sub_pos.mpr P.L.ra))]

theorem loc_v : P.loc P.L.v = 1 := by
  rw [loc,p,div_mul_cancel₀ _ (sub_pos.mpr P.L.rv).ne',div_self P.L.va.ne']

theorem loc_low (hx : P.L.r < x) (hv : x < P.L.v) : P.loc x < 1 :=
  (P.loc_mono hx hv).trans_eq P.loc_v

theorem inv_eq (x : ℝ) : P.inv x = (P.loc x)⁻¹ := by rw [inv,loc,inv_div]

theorem inv_drop (hx : P.L.a < x) (hy : x < y) : P.inv y < P.inv x := by
  rw [P.inv_eq,P.inv_eq]
  exact (inv_lt_inv₀ (P.loc_pos (hx.trans hy)) (P.loc_pos hx)).mpr
    (P.loc_mono (P.L.ra.trans hx) hy)

theorem inv_p (hx : P.L.a < x) : P.p < P.inv x := by
  rw [inv,lt_div_iff₀ (sub_pos.mpr hx)]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left P.L.ra _) P.pp

theorem Cp : 0 < P.C := P.loc_pos P.L.ac
theorem CS : P.C < P.S := P.loc_mono P.L.rc P.L.cs
theorem Xp : 0 < P.X := P.loc_pos P.L.aξ
theorem XS : P.X < P.S := P.loc_mono P.L.rξ P.L.ξs
theorem Sp : 0 < P.S := P.Cp.trans P.CS
theorem SU : P.S < P.U := P.loc_mono P.L.rs P.L.su
theorem U1 : P.U < 1 := P.loc_low P.L.ru P.L.uv
theorem S1 : P.S < 1 := P.SU.trans P.U1
theorem pH : P.p < P.H := P.inv_p P.L.ah
theorem HK : P.H < P.K := P.inv_drop (P.av.trans P.vB) P.Bh
theorem KD : P.K < P.D := P.inv_drop P.L.ad P.dB
theorem D1 : P.D < 1 := by
  have h := P.inv_drop P.av P.L.vd
  rwa [P.inv_eq P.L.v,P.loc_v,inv_one] at h
theorem Hp : 0 < P.H := P.pp.trans P.pH
theorem Kp : 0 < P.K := P.Hp.trans P.HK
theorem K1 : P.K < 1 := P.KD.trans P.D1
theorem H1 : P.H < 1 := P.HK.trans P.K1
theorem OH : P.O < P.H := P.Op'.trans P.pH
theorem OK : P.O < P.K := P.OH.trans P.HK
theorem αp : 0 < P.α := div_pos (sub_pos.mpr P.OH) P.ωp
theorem α1 : P.α < 1 := (div_lt_one P.ωp).mpr (sub_lt_sub_right P.H1 _)
theorem ωα : P.ω * P.α = P.H - P.O := mul_div_cancel₀ _ P.ωp.ne'
theorem Rp : 0 < P.R := div_pos
  (add_pos (mul_pos P.Op P.ωp) (mul_pos (sub_pos.mpr P.OH) (sub_pos.mpr P.OK)))
  (mul_pos P.Op (pow_pos P.ωp _))

end View

end
end SPR.N9.Beam

