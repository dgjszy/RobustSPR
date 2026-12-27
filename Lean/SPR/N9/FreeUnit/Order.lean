import SPR.N9.FreeUnit.Chart

/-!
# Strict order and sign conditions of the normalized coordinates
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

theorem Qp : 0 < V.Q := div_pos (sub_pos.mpr V.src.vq) V.pos
theorem Kp : 0 < V.K := div_pos (sub_pos.mpr V.src.vk) V.pos
theorem Ep : 0 < V.E := div_pos V.src.lateUnit_pos V.pos
theorem κp : 0 < V.κ := div_pos (sub_pos.mpr V.src.Kk) V.pos
theorem ap : 0 < V.a := div_pos (sub_pos.mpr V.src.iv) V.pos
theorem Dp : 0 < V.D := div_pos (sub_pos.mpr V.src.Kv) (sub_pos.mpr V.src.Kk)
theorem Do : V.D < 1 := (div_lt_one (sub_pos.mpr V.src.Kk)).mpr (sub_lt_sub_right V.src.vk _)
theorem mp : 0 < V.m := V.src.normPt_pos V.src.vk
theorem mo : V.m < 1 := (V.src.normPt_mono V.src.kn).trans_eq V.src.normPt_n
theorem tp : 0 < V.T := V.src.chord.tp
theorem ts : V.T < V.S := V.src.chord.ts
theorem sp : 0 < V.S := V.src.chord.sp
theorem so : V.S < 1 := V.src.chord.so
theorem to_one : V.T < 1 := V.ts.trans V.so
theorem lo : 1 < V.L := V.src.chord.lo
theorem Cp : 0 < V.C := V.src.chord.cp
theorem Co : V.C < 1 := V.src.chord.co
theorem bp : 0 < V.b := div_pos V.src.evenGap_pos V.src.lateUnit_pos
theorem mb : V.m + V.b < V.C := V.src.norm_gap_lt
theorem βp : 0 < V.β := div_pos V.src.evenGap_pos V.pos
theorem pp : 0 < V.p₀ := div_pos V.src.oddGap_pos V.pos
theorem r₁p : 0 < V.r₁ := V.src.roomShare_pos
theorem rp : 0 < V.r := V.src.endFraction_pos
theorem ro : V.r < 1 := V.src.endFraction_lt
theorem Rp : 0 < V.R := V.src.seventhTilt_pos
theorem μp : 0 < V.μ := V.src.earlyMass_pos
theorem μo : V.μ < 1 := V.src.earlyMass_lt
theorem αp : 0 < V.α := V.src.coreGain_pos
theorem θp : 0 < V.θ := V.src.fifthScale_pos
theorem θo : V.θ ≤ 1 := V.src.scale_ceiling
theorem wp : 0 < V.w := mul_pos V.tp V.mp
theorem wo : V.w < 1 := V.src.rootWeight_lt
theorem risk_pos : 0 < V.risk := V.src.lateRisk_pos
theorem cost_pos : 0 < V.cost := V.src.headTerm_pos
theorem price_ge : 1 ≤ V.price := V.src.pFee_ge
theorem floor_pos : 0 < V.floor := V.src.chartFloor_pos
theorem mass_pos : 0 < V.mass := V.src.lateScale_pos

theorem ip : 0 < V.i := V.positive V.src.zi
theorem iA : V.i < V.A := V.mono V.src.iK
theorem Ao : V.A < 1 := (V.mono V.src.Kv).trans_eq V.fifth
theorem io : V.i < 1 := V.iA.trans V.Ao
theorem Ap : 0 < V.A := V.ip.trans V.iA
theorem ξp : 0 < V.ξ := V.positive V.src.zξ
theorem ξπ : V.ξ < V.π := V.mono V.src.ξπ
theorem πi : V.π < V.i := V.mono V.src.πi
theorem ηξ : V.η < V.ξ := V.mono V.src.ηξ
theorem ηp : 0 < V.η := V.positive V.src.zη
theorem ρη : V.ρ < V.η := V.mono V.src.ρη
theorem ρp : 0 < V.ρ := V.positive (V.src.za.trans V.src.aρ)
theorem cp : 0 < V.c := V.positive V.src.zc
theorem cπ : V.c < V.π := V.mono V.src.cπ
theorem Δp : 0 < V.Δ := div_pos (sub_pos.mpr V.src.cs) V.pos
theorem fp : 0 < V.f := div_pos (sub_pos.mpr V.src.αz) V.pos
theorem ωp : 0 < V.ω := div_pos V.src.origin V.pos
theorem up : 0 < V.u := div_pos V.src.shiftLength_pos V.pos
theorem νp : 0 < V.ν := div_pos V.src.zpos V.src.vpos
theorem νo : V.ν < 1 := (div_lt_one V.src.vpos).mpr V.src.zv

theorem ko : 1 < V.k := V.fifth.symm.trans_lt (V.mono V.src.vk)
theorem kn : V.k < V.n := V.mono V.src.kn
theorem nq : V.n < V.q := V.mono V.src.nq
theorem kp : 0 < V.k := one_pos.trans V.ko
theorem np : 0 < V.n := V.kp.trans V.kn
theorem qp : 0 < V.q := V.np.trans V.nq


end SPR.N9.FreeUnit.Chart
end
