import SPR.N9.Quartet.Plot

/-!
# The two distant zeros remain distinct for arbitrary fourth coefficients
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} (I : Plot L)

theorem ζp : 0 < 1 + L.W.coeff 4 := add_pos_of_pos_of_nonneg zero_lt_one (L.ok.widths _ _)
theorem τβ : L.τ < I.β := L.τη.trans I.eβ
theorem βp : 0 < I.β := L.τp.trans I.τβ
theorem βv : I.β < L.v := I.βu.trans L.uv
theorem βy : I.β < L.y := I.βv.trans L.vy
theorem Ωp : I.Ω < L.p := I.ΩN.trans L.N₁p
theorem Ωl : I.Ω < L.l := I.Ωp.trans L.pl
theorem Ωw : I.Ω < L.w := I.Ωl.trans L.lw
theorem wW : L.w < I.W := L.wo.trans I.oW
theorem lZ : L.l < I.Z := L.lo₁.trans I.oZ
theorem vΩ : L.v < I.Ω := L.vy.trans I.yΩ
theorem βΩ : I.β < I.Ω := I.βy.trans I.yΩ
theorem ΩZ : I.Ω < I.Z := I.Ωl.trans I.lZ
theorem ΩW : I.Ω < I.W := I.Ωw.trans I.wW
theorem βW : I.β < I.W := I.βΩ.trans I.ΩW
theorem pZ : L.p < I.Z := L.pl.trans I.lZ
theorem pW : L.p < I.W := L.pw.trans I.wW
theorem mW : L.m < I.W := L.mp.trans I.pW
theorem mZ : L.m < I.Z := L.mp.trans I.pZ

theorem ZW : I.Z < I.W := by
  have h := L.positive (L.wp.trans I.wW)
  rw [I.gap] at h
  simp only [sub_self,mul_zero,zero_mul,zero_sub,neg_pos] at h
  have he := neg_of_mul_neg_left h (L.late (I.vΩ.trans I.ΩW)).le
  exact sub_neg.mp (neg_of_mul_neg_right he (mul_pos (ζp (L := L)) (sub_pos.mpr I.ΩW)).le)

theorem apos {t : ℝ} (hl : I.β < t) (hr : t < I.W) : 0 < I.a t :=
  mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)

theorem bpos {t : ℝ} (hl : I.Ω < t) (hr : t < I.Z) : 0 < I.b t :=
  mul_pos (mul_pos (ζp (L := L)) (sub_pos.mpr hl)) (sub_pos.mpr hr)

theorem corepos {t : ℝ} (ha : 0 < t) (ht : t ≠ L.τ) (hw : t ≠ L.w) : 0 < I.Y t :=
  mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht)) (add_pos ha I.gp))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hw.symm))

theorem au : 0 < I.a L.u := I.apos I.βu (L.uv.trans (L.vp.trans I.pW))
theorem av : 0 < I.a L.v := I.apos I.βv (L.vp.trans I.pW)
theorem bv : I.b L.v < 0 := mul_neg_of_neg_of_pos
  (mul_neg_of_pos_of_neg (ζp (L := L)) (sub_neg.mpr I.vΩ)) (sub_pos.mpr (L.vp.trans I.pZ))
theorem bp : 0 < I.b L.p := I.bpos I.Ωp I.pZ
theorem am : 0 < I.a L.m := I.apos (I.βv.trans L.vm) I.mW
theorem ap : 0 < I.a L.p := I.apos (I.βv.trans L.vp) I.pW

end Plot

end
end SPR.N9.Quartet

