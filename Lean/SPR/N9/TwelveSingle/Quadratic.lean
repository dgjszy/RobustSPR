import SPR.N9.TwelveSingle.Sharp

/-!
# An exact second-degree substitute for the disputed shifted inequality
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

variable {hs : C.row = 6} {L : Twin.Pair}

def penalty := (C.s-C.τ)*(C.h-C.τ)*(C.l-C.τ)*(C.w-C.τ)

theorem penalty_pos : 0 < C.penalty :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr C.τs) (sub_pos.mpr C.τh'))
    (sub_pos.mpr C.τl)) (sub_pos.mpr C.τw)

theorem paid (hu : C.Upper hs L) (hv : (C.capture hs L).Live) :
    (C.earlyRatio*C.initialSlope L)^2*C.penalty < 4*C.earlyRatio*(C.b-C.τ)^2 := by
  have hq := C.earlyPos
  have hp := C.penalty_pos
  have hr := C.center_pos hu
  have hh := C.sharp hu
  have he : C.earlyRatio*C.penalty < L.val C.τ*(C.b-C.τ)^2 := by
    unfold penalty
    simpa only [mul_assoc] using hh
  have h₁ : (C.initialSlope L)^2 ≤ 4 / L.val C.τ := by
    have ht : (C.τ-L.m)^2 ≤ L.val C.τ := hv.square C.τ
    unfold initialSlope
    field_simp
    linarith only [ht]
  rw [mul_pow]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    h₁ (sq_nonneg C.earlyRatio)) hp.le)
  field_simp
  linarith only [he]

def excess := C.earlyRatio*(2/(C.a-C.τ)+C.charge)-1/(C.a-C.τ)

/-- The upper bound keeps both true distances h−τ, l−τ and uses no trace assumption. -/
theorem upper_budget (hs : C.row = 6) :
    (max 0 C.excess)^2*C.penalty < 4*C.earlyRatio*(C.b-C.τ)^2 := by
  obtain ⟨L,hv,hu⟩ := C.real_live hs
  have he := C.paid (hs := hs) (L := L) hu hv
  apply lt_of_le_of_lt _ he
  apply mul_le_mul_of_nonneg_right _ C.penalty_pos.le
  rcases le_total C.excess 0 with ht|ht
  · rw [max_eq_left ht,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [max_eq_right ht]
  exact pow_le_pow_left₀ ht (sub_le_iff_le_add'.mpr (C.budget_slope (hs := hs) (L := L) hu)) _

end
end SPR.N9.Pole44.Chart
