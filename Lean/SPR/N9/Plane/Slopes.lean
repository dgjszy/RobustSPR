import SPR.N9.Plane.Lift

/-!
# Two finite strict slope tests at every permitted auxiliary scale
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

def u₁ (m x : ℝ) := P.R m x * ((P.c + x) / (P.z + x))
def u₂ (m x : ℝ) := P.R m x * ((1 - x) ^ 4 / ((P.z + x) * (P.h - x) * (1 - P.ρ ^ 2 * x)))

theorem at_one : P.Range 1 := ⟨one_pos,le_rfl,by simpa using P.m1.le⟩

theorem Rp {m x : ℝ} (g : P.Tests) (h : P.Range m) (hx : 0 < x) (hu : x < 1) :
    0 < P.R m x := div_pos (single hx hu h.sq1) (pow_pos (h.root g hx hu) 2)

def extra (x : ℝ) := (1 - x) ^ 4 / ((P.z + x) * (P.h - x)) * (1 - P.a / x)

theorem extra_pos : 0 < P.extra P.b :=
  mul_pos (div_pos (pow_pos (sub_pos.mpr P.b1) 4)
    (mul_pos (add_pos P.zp P.bp) (sub_pos.mpr P.bh)))
    (sub_pos.mpr ((div_lt_one P.bp).mpr P.ab))

theorem lift_extra (g : P.Tests) (m : ℝ) {x : ℝ} (hx : P.a < x) (hu : x < P.h) :
    P.u₂ m x = P.adjust x * (P.R m x * P.extra x) := by
  have hp := P.ap.trans hx
  have h₁ := single hp (hu.trans P.h1) (g.rho_k.trans P.k1).le
  have h₂ := mul_pos (add_pos P.zp hp) (sub_pos.mpr hu)
  have h₃ := sub_pos.mpr ((div_lt_one hp).mpr hx)
  rw [u₂,adjust,extra,mul_left_comm _ (P.R m x)]
  congr 1
  rw [div_mul_eq_mul_div ((1 - x) ^ 4),div_mul_div_comm,div_eq_div_iff (mul_pos h₂ h₁).ne'
    (mul_pos (mul_pos h₁ h₃) h₂).ne']
  ring

namespace Tests
variable {P} (g : P.Tests) {m : ℝ}
include g

theorem slope₁ (h : P.Range m) : P.falls (P.u₁ m) :=
  P.lift g h (fun x => (P.c + x) / (P.z + x))
    (div_pos (add_pos P.cp P.bp) (add_pos P.zp P.bp)) g.first

theorem slope₂ (h : P.Range m) : P.falls (P.u₂ m) := by
  have hs : P.falls fun x => P.base x * P.extra x := by
    simpa only [falls,Data.last,extra,mul_assoc] using g.last
  exact P.swap (P.lift g h P.extra P.extra_pos hs)
    (mul_pos (P.Rp g h P.bp P.b1) P.extra_pos) (P.adjusted g)
    (one_div_pos.mpr (P.root_base g P.at' P.t1))
    (P.lift_extra g m P.ab P.bh) (P.lift_extra g m P.at' P.th)
end Tests

end Data

end
end SPR.N9.Plane
