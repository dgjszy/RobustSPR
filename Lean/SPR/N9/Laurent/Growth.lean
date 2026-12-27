import SPR.N9.Laurent.Line

/-!
# The true endpoint readings strengthen the comparison after translation
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)


theorem zpos : 0 < F.Z F.A.m := by
  have hv : 0 < F.A.V F.A.m := mul_pos (sub_pos.mpr F.A.xm) (sub_pos.mpr F.A.ym)
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr (F.ry.trans F.A.ym))
    (sub_pos.mpr (F.bu.trans F.um))) hv) (mul_pos F.A.pm' (F.Upos F.A.vm))

theorem excess : F.I.ζ * (F.A.m - F.o) < F.Z F.A.m := by
  rw [F.delta F.A.vm,line]
  exact lt_add_of_pos_right _ (div_pos (div_pos (F.dw.pos _ F.A.pm') F.A.pm')
    (mul_pos F.I.wp (F.Upos F.A.vm)))

theorem growth (b : Bool) : F.Z F.A.m < (F.meter b).χ * (F.I.ζ * (F.meter b).gap) := by
  let f := fun t => F.B.H.eval t + F.I.ω * (t - F.I.β) * F.B.V t
  let c := (F.B.m - F.B.x) / (F.B.p - F.B.x)
  have hc := div_pos (sub_pos.mpr F.B.xm) (sub_pos.mpr (F.B.xm.trans F.B.mp))
  have hg : f F.B.m / F.B.U F.B.m < c * (f F.B.p / F.B.U F.B.p) :=
    Five.growth F.I.rise F.B.ym F.B.mp
  let a := F.I.ω * F.I.ζ * (F.B.p - F.I.Ω)
  have hp : F.B.p * f F.B.p < a * (F.B.p + F.I.ρ) * F.B.U F.B.p := by
    have h := F.B.hp
    rw [F.I.gap] at h
    unfold f a
    linarith only [h]
  have hm := F.B.pm'
  have ht := F.B.ppos
  have hu := mul_pos (sub_pos.mpr (F.B.uv.trans F.B.vm)) (sub_pos.mpr F.B.vm)
  have hv := mul_pos (sub_pos.mpr (F.B.uv.trans (F.B.vm.trans F.B.mp)))
    (sub_pos.mpr (F.B.vm.trans F.B.mp))
  have he : F.I.ω * F.Z F.A.m * ((F.B.m + F.I.ρ) / F.B.m) < f F.B.m / F.B.U F.B.m := by
    rw [Z,F.U,F.V,show F.A.m - F.I.ρ = F.B.m from add_sub_cancel_right _ _,
      show F.A.m - F.β = F.B.m - F.I.β from add_sub_add_right_eq_sub _ _ _]
    have h₁ := F.A.pm'
    have h₂ : 0 < F.B.U F.B.m := hu
    have hw : F.A.m = F.B.m + F.I.ρ := rfl
    unfold f
    rw [← hw]
    field_simp
    linarith only [F.hm]
  have hf : f F.B.p / F.B.U F.B.p < a * ((F.B.p + F.I.ρ) / F.B.p) := by
    have h₂ : 0 < F.B.U F.B.p := hv
    field_simp
    linarith only [hp]
  have hh := he.trans (hg.trans (mul_lt_mul_of_pos_left hf hc))
  have ha : (F.B.p + F.I.ρ) / F.B.p < (F.B.m + F.I.ρ) / F.B.m := by
    rw [div_lt_div_iff₀ ht hm]
    linarith only [mul_lt_mul_of_pos_left F.B.mp F.I.rp]
  change F.Z F.A.m < (F.A.m - F.A.x) / (F.A.p - F.A.x) * (F.I.ζ * (F.A.p - F.o))
  rw [show F.A.m - F.A.x = F.B.m - F.B.x from add_sub_add_right_eq_sub _ _ _,
    show F.A.p - F.A.x = F.B.p - F.B.x from add_sub_add_right_eq_sub _ _ _,
    show F.A.p - F.o = F.B.p - F.I.Ω from add_sub_add_right_eq_sub _ _ _]
  apply lt_of_mul_lt_mul_left _ F.I.wp.le
  apply lt_of_mul_lt_mul_right _ (div_pos (add_pos ht F.I.rp) ht).le
  have ht' := mul_lt_mul_of_pos_left ha (mul_pos F.I.wp F.zpos)
  unfold a c at hh
  linarith only [hh,ht']

end Frame

end
end SPR.N9.Laurent

