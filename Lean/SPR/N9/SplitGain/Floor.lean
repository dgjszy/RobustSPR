import SPR.N9.SplitGain.Tilt
import SPR.N9.SplitGain.Swing
import SPR.N9.SplitGain.Ceiling

/-!
# The unmoved low pole is necessary and supplies the gain floor
-/

namespace SPR.N9.SplitGain

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)


abbrev Pr := SplitGain.low L.r L.c L.s L.d L.k L.h / (L.v - L.r)
abbrev Ps := second L.r L.c L.s L.d L.k L.h / (L.v - L.s)

theorem forward_gap :
    L.v - L.u < L.Y * ((L.v - L.s) * L.Z L.v - (L.u - L.s) * L.Z L.u) := by
  linarith only [forward L.αξ L.ξs L.su L.uv L.above L.below]

theorem shift_pos : L.η < L.r + L.α := by
  by_contra! h
  let Z₀ := fun x ↦ fraction x L.c 0 L.s * ψ L.d L.k L.h x
  have he {x : ℝ} (hx : L.s < x) : Z₀ x = (x - L.r) / x * L.Z x := by
    have h₁ := L.rp.trans (L.rs.trans hx)
    have h₂ := sub_pos.mpr (L.rs.trans hx)
    simp only [Z₀,fraction,Z,sub_zero]
    field_simp
  have hs := (swing (le_refl 0) (L.rp.trans L.rc) L.cs L.su L.uv L.vd L.dk L.kh
    (L.tilt_zero h) (rfl : Z₀ L.u = _) (rfl : Z₀ L.v = _)).2.1
  rw [he L.su,he L.sv] at hs
  simp only [SplitGain.low,zero_mul,zero_div,mul_zero,sub_neg] at hs
  have hm : (L.u - L.r) / L.u < (L.v - L.r) / L.v := by
    rw [div_lt_div_iff₀ L.up L.vp]
    linarith only [mul_pos L.rp (sub_pos.mpr L.uv)]
  have hf := pos_of_mul_pos_right ((sub_pos.mpr L.uv).trans L.forward_gap) L.Y_pos.le
  have hr := mul_pos (sub_pos.mpr L.sv) (L.Z_pos L.sv L.vd)
  linarith only [hs,mul_lt_mul_of_pos_right hm hr,
    mul_pos (div_pos (sub_pos.mpr L.ru) L.up) hf]

theorem α_floor : L.a - L.r < L.α := by linarith only [L.shift_pos,L.aη]

theorem residues :
    L.Z L.v < L.Pr + L.Ps ∧
    (L.v - L.s) * L.Z L.v - (L.u - L.s) * L.Z L.u <
      (L.v - L.u) * (L.s - L.r) * L.Pr / (L.u - L.r) ∧
    (L.v - L.u) * (L.s - L.r) * L.Ps / (L.u - L.s) <
      (L.u - L.r) * L.Z L.u - (L.v - L.r) * L.Z L.v :=
  swing L.rp.le L.rc L.cs L.su L.uv L.vd L.dk L.kh L.tilted rfl rfl

theorem floor : L.J L.r * (L.v - L.r) * (L.u - L.r) / (L.r * (L.c - L.r)) < L.Y := by
  have he := L.forward_gap.trans (mul_lt_mul_of_pos_left L.residues.2.1 L.Y_pos)
  have hr := L.rp
  have h₁ := sub_pos.mpr L.uv
  have h₂ := sub_pos.mpr L.rs
  have h₃ := sub_pos.mpr L.ru
  have h₄ := sub_pos.mpr L.rv
  have h₅ := sub_pos.mpr (L.rv.trans L.vd)
  have h₆ := sub_pos.mpr (L.rv.trans L.vk)
  have h₇ := sub_pos.mpr (L.rv.trans L.vh)
  have h₈ := sub_pos.mpr L.rc
  rw [Pr,SplitGain.low,ψ] at he
  rw [J]
  field_simp at he ⊢
  exact he

end Frame

end
end SPR.N9.SplitGain

