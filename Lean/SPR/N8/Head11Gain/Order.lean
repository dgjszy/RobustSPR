import SPR.N8.Head11Gain.Frame

/-!
# Order and denominators for the head comparison
-/

namespace SPR.N8.Head11Gain

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem πi : R.π < R.i := (lt_add_of_pos_left _ H.ap).trans H.sum
theorem ηp : 0 < R.η := H.ap.trans H.aη
theorem ab : R.a < R.b := H.aη.trans H.ηb
theorem ac : R.a < R.c := H.ab.trans H.bc
theorem aπ : R.a < R.π := H.ac.trans H.cπ
theorem aξ : R.a < R.ξ := H.aη.trans H.ηξ
theorem ηc : R.η < R.c := H.ηb.trans H.bc
theorem ηπ : R.η < R.π := H.ηξ.trans H.ξπ
theorem bpos : 0 < R.b := H.ap.trans H.ab
theorem cp : 0 < R.c := H.ap.trans H.ac
theorem πp : 0 < R.π := H.ap.trans H.aπ
theorem bπ : R.b < R.π := H.bc.trans H.cπ
theorem ai : R.a < R.i := H.aπ.trans H.πi
theorem bi : R.b < R.i := H.bπ.trans H.πi
theorem ci : R.c < R.i := H.cπ.trans H.πi
theorem xi : R.ξ < R.i := H.ξπ.trans H.πi
theorem ip : 0 < R.i := H.ap.trans H.ai
theorem np : 0 < R.n := H.ip.trans H.inp
theorem a1 : R.a < 1 := H.ac.trans H.c1
theorem b1 : R.b < 1 := H.bc.trans H.c1
theorem rp : 0 < R.r := mul_pos H.ap H.zp
theorem z1 : R.z < 1 := by linarith only [H.z2, H.zp]
theorem ra : R.r < R.a := mul_lt_of_lt_one_right H.ap H.z1
theorem rc : R.r < R.c := H.ra.trans H.ac
theorem Ip : 0 < R.I := by unfold Frame.I;linarith only [H.sum]
theorem rate_pos : 0 < R.rate := div_pos H.zp H.cp

theorem z_half : 2 * R.z * (1 - R.z) * R.a < (1 - 2 * R.z) * R.b := by
  apply lt_of_mul_lt_mul_left _ H.ap.le
  have he := H.half
  unfold Frame.r at he
  linarith only [he]

theorem β_rate : R.β < R.rate * (1 + R.a / R.π) := by
  have hh : R.i * R.π < (R.i - R.a) * (R.π + R.a) := by
    linarith only [mul_pos H.ap (sub_pos.mpr H.sum)]
  have hp := H.πp
  have hc := H.cp
  unfold Frame.rate
  field_simp
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr H.ai).le
  linarith only [mul_lt_mul_of_pos_right H.price hp, mul_lt_mul_of_pos_left hh H.zp]

end Valid

end
end SPR.N8.Head11Gain
