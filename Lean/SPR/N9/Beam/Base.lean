import SPR.N9.Beam.Order

/-!
# Normalized gaps and the compact parameters
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


theorem lp : 0 < P.lam := div_pos (sub_pos.mpr P.S1) P.Sp
theorem lS : P.lam * P.S = 1 - P.S := div_mul_cancel₀ _ P.Sp.ne'
theorem Zp : 0 < P.Z := div_pos P.Cp P.Sp
theorem Z1 : P.Z < 1 := (div_lt_one P.Sp).mpr P.CS
theorem ZS : P.Z * P.S = P.C := div_mul_cancel₀ _ P.Sp.ne'
theorem tp : 0 < P.t := Real.sqrt_pos.mpr (sub_pos.mpr P.Z1)
theorem t₂ : P.t ^ 2 = 1 - P.Z := Real.sq_sqrt (sub_pos.mpr P.Z1).le
theorem t1 : P.t < 1 := by nlinarith only [P.t₂,P.Zp]
theorem qp : 0 < P.q := div_pos (sub_pos.mpr P.XS) P.Sp
theorem q1 : P.q < 1 := (div_lt_one P.Sp).mpr (sub_lt_self _ P.Xp)
theorem qS : P.q * P.S = P.S - P.X := div_mul_cancel₀ _ P.Sp.ne'
theorem tS : P.t ^ 2 * P.S = P.S - P.C := by rw [P.t₂,sub_mul,one_mul,P.ZS]
theorem Rp' : 0 < P.O * P.ω + (P.H - P.O) * (P.K - P.O) :=
  add_pos (mul_pos P.Op P.ωp) (mul_pos (sub_pos.mpr P.OH) (sub_pos.mpr P.OK))
theorem R_eq : P.R * (P.O * P.ω ^ 2) = P.O * P.ω + (P.H - P.O) * (P.K - P.O) :=
  div_mul_cancel₀ _ (mul_pos P.Op (pow_pos P.ωp _)).ne'
theorem ωR : P.ω * P.R = 1 + P.α * (P.K - P.O) / P.O := by
  rw [R,α]
  have hp := P.Op
  have hw := P.ωp
  field_simp

variable {v x : ℝ}

theorem linear (hv : P.L.r < v) :
    (1 - P.p * P.loc v) * (v - P.L.r) = P.L.a - P.L.r := by
  have hp := P.pp
  have hh := sub_pos.mpr hv
  rw [loc,sub_mul,one_mul,mul_assoc P.p,div_mul_eq_mul_div]
  field_simp
  ring

theorem origin (hv : P.L.r < v) :
    (1 - P.O * P.loc v) * (P.L.a * (v - P.L.r)) = v * (P.L.a - P.L.r) := by
  have ha := P.L.ap
  have hp := P.pp
  have hh := sub_pos.mpr hv
  rw [loc,O]
  field_simp
  ring

theorem linear_root (hx : P.L.a < x) (hv : P.L.r < v) :
    (1 - P.inv x * P.loc v) * ((x - P.L.a) * (v - P.L.r)) = (x - v) * (P.L.a - P.L.r) := by
  have hp := P.pp
  have hh := sub_pos.mpr hv
  have hr := sub_pos.mpr hx
  rw [inv,loc]
  field_simp
  ring

theorem gap {u : ℝ} (hu : P.L.r < u) (hv : P.L.r < v) :
    (P.loc v - P.loc u) * P.p * (u - P.L.r) * (v - P.L.r) = (v - u) * (P.L.a - P.L.r) := by
  have hp := P.pp
  have hh := sub_pos.mpr hv
  have hr := sub_pos.mpr hu
  rw [loc,loc]
  field_simp
  ring

end View

end
end SPR.N9.Beam

