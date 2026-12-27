import SPR.N9.TwelveSingle.Separation

/-!
# The exact radius at the first pin before discarding any late ratio
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

def Upper (hs : C.row = 6) (L : Twin.Pair) :=
  ∀ t, (C.S true true).eval t = C.scale true * (C.capture hs L).P t

variable {hs : C.row = 6} {L : Twin.Pair}

theorem radius_eq (hu : C.Upper hs L) :
    C.scale true * (L.val C.τ*(C.a-C.τ)^2*(C.b-C.τ)^2*(C.m-C.τ)^2) =
      C.hi * C.fiveLayout.X C.τ * C.E.eval C.τ := by
  have he := C.identity C.τ
  rw [C.at_τ,zero_add,C.high,hu] at he
  rw [← he.symm]
  change _ = C.scale true * (L.val C.τ*(C.τ-C.a)^2*(C.τ-C.b)^2*(C.τ-C.m)^2)
  rw [sub_sq_comm C.τ C.a,sub_sq_comm C.τ C.b,sub_sq_comm C.τ C.m]

theorem light : 0 < C.fiveLayout.X C.τ :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr C.τr) (sub_pos.mpr C.τs))
    (sub_pos.mpr C.τh')) (sub_pos.mpr C.τl)

theorem radius_gt (hu : C.Upper hs L) :
    C.fiveLayout.X C.τ * ((C.ρ-C.τ)*(C.π-C.τ)*(C.γ-C.τ)*(C.δ-C.τ)) <
      L.val C.τ*(C.a-C.τ)^2*(C.b-C.τ)^2*(C.m-C.τ)^2 := by
  apply lt_of_mul_lt_mul_left _ (C.sp true).le
  rw [C.radius_eq hu]
  have he := mul_lt_mul_of_pos_left C.first_spend (mul_pos C.hp C.light)
  rw [C.far] at he
  unfold scale
  exact lt_of_eq_of_lt (by ac_rfl) he

end
end SPR.N9.Pole44.Chart
