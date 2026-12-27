import SPR.N9.Beam.Four

/-!
# Two reciprocal rates expressed in the first projective chart
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


theorem wR : P.r P.w < P.r P.L.h := P.r_drop P.L.vh P.hw
theorem yR : P.r P.y < P.r P.w := P.r_drop P.vw P.wy
theorem jR : P.r P.L.j < P.r P.y := P.r_drop P.vy P.yj
theorem lR : P.r P.L.l < P.r P.L.j := P.r_drop P.vj P.L.jl
theorem zR : P.r P.L.z < P.r P.L.l := P.r_drop P.vl P.L.lz
theorem hR : P.r P.L.h < P.r P.L.d := P.r_drop P.L.vd P.L.dh
theorem eR : P.e < P.r P.L.z := P.e_r P.vz
theorem hpos : 0 < P.r P.L.h := P.ep.trans (P.e_r P.L.vh)
theorem bk : 1 < P.k P.b := P.ka.symm.trans_lt (P.k_rise P.ab P.bv)
theorem ck : P.k P.b < P.k P.L.c := P.k_rise P.bc P.L.cv
theorem sk : P.k P.L.c < P.k P.L.s := P.k_rise P.L.cs P.L.sv

theorem rH : P.r P.L.h * (1 - P.H) = P.H - P.O := by
  unfold r H O inv p e
  have ha := P.L.ap
  have hr := sub_pos.mpr P.L.rv
  have hh := sub_pos.mpr P.L.vh
  have hp := sub_pos.mpr P.L.ah
  field_simp
  ring

theorem rα : P.r P.L.h * (1 - P.α) = P.α := by
  apply mul_left_cancel₀ P.ωp.ne'
  have he : P.ω * (1 - P.α) = 1 - P.H := by
    rw [mul_sub,mul_one,P.ωα,ω]
    ring
  rw [mul_left_comm,he,P.rH,P.ωα]

theorem kS : (P.k P.L.s - P.O) * (1 - P.S) = P.ω := by
  unfold ω k O S loc e p
  have ha := P.L.ap
  have hr := sub_pos.mpr P.L.rv
  have hs := sub_pos.mpr P.L.sv
  have hp := sub_pos.mpr P.L.rs
  have hv := sub_pos.mpr P.av
  field_simp
  ring

theorem klam : (P.k P.L.s - 1) * P.lam = P.ω := by
  apply mul_right_cancel₀ P.Sp.ne'
  rw [mul_assoc,P.lS]
  have he := P.kS
  unfold ω at *
  linarith only [he]

end View

end
end SPR.N9.Beam

