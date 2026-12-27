import SPR.N9.TwelveSingle.Radius

/-!
# Bounding the cost of the centre by the same radius
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

def earlyRatio := (C.r-C.τ)/(C.a-C.τ)

theorem earlyPos : 0 < C.earlyRatio := div_pos (sub_pos.mpr C.τr) (sub_pos.mpr C.τa)

theorem τm' : C.τ < C.m := C.τh'.trans C.hm

theorem radius_cancel {hs : C.row = 6} {L : Twin.Pair} (hu : C.Upper hs L) :
    C.earlyRatio * (C.h-C.τ) * (C.m-C.τ) < L.val C.τ := by
  have hr := sub_pos.mpr C.τr
  have ha := sub_pos.mpr C.τa
  have hb := sub_pos.mpr C.τb
  have hh := sub_pos.mpr C.τh'
  have hm := sub_pos.mpr C.τm'
  have h₁ : (C.r-C.τ)*(C.b-C.τ)*(C.h-C.τ)*(C.m-C.τ) ≤ C.fiveLayout.X C.τ :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (C.bc.trans (C.cw.trans C.ws)).le _) hr.le) hh.le)
      (sub_le_sub_right (C.mp.trans C.pl).le _) hm.le
      (mul_pos (mul_pos hr (sub_pos.mpr C.τs)) hh).le
  have hπ := C.bc.trans (C.cw.trans (C.wξ.trans C.ξπ))
  have h₂ := mul_le_mul (sub_le_sub_right C.aρ.le C.τ)
    (sub_le_sub_right hπ.le C.τ) hb.le (ha.trans_le (sub_le_sub_right C.aρ.le _)).le
  have h₃ := mul_le_mul h₂ (sub_le_sub_right (C.mγ hs).le C.τ)
    hm.le ((mul_pos ha hb).le.trans h₂)
  have h₄ := mul_le_mul h₃ (sub_le_sub_right ((C.mγ hs).trans C.γδ).le C.τ)
    hm.le ((mul_pos (mul_pos ha hb) hm).le.trans h₃)
  have ht := (mul_le_mul h₁ h₄ (mul_pos (mul_pos (mul_pos ha hb) hm) hm).le C.light.le).trans_lt
    (C.radius_gt hu)
  apply lt_of_mul_lt_mul_right _ (sq_pos_of_pos hm).le
  apply lt_of_mul_lt_mul_right _ (sq_pos_of_pos hb).le
  apply lt_of_mul_lt_mul_right _ (sq_pos_of_pos ha).le
  rw [show ∀ z : ℝ, z*(C.m-C.τ)^2*(C.b-C.τ)^2*(C.a-C.τ)^2 =
    z*(C.a-C.τ)^2*(C.b-C.τ)^2*(C.m-C.τ)^2 from fun _ => by ac_rfl]
  unfold earlyRatio
  convert ht using 1 <;> field_simp

end
end SPR.N9.Pole44.Chart
