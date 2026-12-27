import SPR.N9.Beam.Base
import SPR.N9.Beam.Jet

/-!
# The early chart normalizes the first two region-one contacts
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


def step := P.S * P.p
def m := P.loc P.b / P.S
def I (x : ℝ) := P.S * P.inv x
def A (x : ℝ) := 1 - P.I x * P.m
def earlyAxis : Axis :=
  ⟨P.L.a,P.b,(P.L.a - P.L.r) / (P.b - P.L.r),P.step * (P.L.a - P.L.r),P.step,
    div_pos (sub_pos.mpr P.L.ra) (sub_pos.mpr (P.L.ra.trans P.ab)),
    (mul_pos (mul_pos P.Sp P.pp) (sub_pos.mpr P.L.ra)).ne'⟩

theorem step_pos : 0 < P.step := mul_pos P.Sp P.pp
theorem step_one : P.step < 1 := (mul_lt_of_lt_one_right P.Sp P.p1).trans P.S1
theorem mp : 0 < P.m := div_pos (P.loc_pos P.ab) P.Sp
theorem mZ : P.m < P.Z := div_lt_div_of_pos_right
    (P.loc_mono (P.L.ra.trans P.ab) P.bc) P.Sp
theorem m1 : P.m < 1 := P.mZ.trans P.Z1

theorem I_step {x : ℝ} (h : P.L.a < x) : P.step < P.I x :=
  mul_lt_mul_of_pos_left (P.inv_p h) P.Sp

theorem I_anti {x y : ℝ} (h : P.L.a < x) (h' : x < y) : P.I y < P.I x :=
  mul_lt_mul_of_pos_left (P.inv_drop h h') P.Sp

theorem I_cross {x : ℝ} (h : P.L.a ≠ x) :
    P.I x * (P.L.a - x) = P.step * (P.L.r - x) := by
  rw [I,inv,step,← neg_sub x P.L.a,mul_neg,mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]
  ring

theorem I₀ : P.I 0 = P.S * P.O := by simp [I,inv,O]
theorem Ir : P.I P.L.r = 0 := by simp [I,inv]
theorem Is : P.I P.L.s = 1 := by
  rw [I,P.inv_eq]
  exact mul_inv_cancel₀ P.Sp.ne'
theorem Ib : P.I P.b * P.m = 1 := by
  have ha := P.loc_pos P.ab
  have hs := P.Sp
  rw [I,m,P.inv_eq]
  field_simp
theorem Ic : P.I P.L.c * P.Z = 1 := by
  have ha := P.loc_pos P.L.ac
  have hs := P.Sp
  rw [I,Z,C,P.inv_eq]
  field_simp
theorem Im : P.earlyAxis.m = 1 - P.step * P.m := by
  change (P.L.a - P.L.r) / (P.b - P.L.r) = _
  rw [step,m,mul_assoc P.S,mul_left_comm P.S,
    mul_div_cancel₀ _ P.Sp.ne',div_eq_iff (sub_pos.mpr (P.L.ra.trans P.ab)).ne']
  exact (P.linear (P.L.ra.trans P.ab)).symm

end View

end
end SPR.N9.Beam

