import SPR.N9.Jump.Coordinates

/-!
# An exact positive factor for the angular term of the cube
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Jump
variable (P : Data)

def tiltJ := 1 + (1 - P.ρ) * P.jt * P.jd

theorem b₀_inv : (1 - P.b) * P.b₀ = 1 := by
  rw [sub_mul,P.b₀_eq,b₀]
  ring
theorem t₀_inv : (1 - P.t) * P.t₀ = 1 := by
  rw [sub_mul,P.t₀_eq,t₀]
  ring
theorem tilt_eq : P.tiltJ = (1 - P.ρ * P.t) * P.t₀ := by
  rw [tiltJ,mul_assoc _ P.jt,← P.t₀_eq]
  linarith only [P.t₀_inv]

theorem angular_one (g : P.Tests) :
    P.angular 1 * (1 - P.ρ * P.t) ^ 2 =
    P.ρ ^ 2 * (1 - P.t) - (1 - P.ρ) ^ 2 * P.b₀ := by
  have hb := sub_pos.mpr P.b1
  have ht := single P.tp P.t1 g.rho1.le
  simp only [angular,one_pow,one_mul]
  rw [div_mul_eq_mul_div,mul_div_mul_right _ _ (pow_pos ht 2).ne',div_eq_iff hb.ne']
  linear_combination (1 - P.ρ) ^ 2 * P.b₀_inv

theorem angle_J (g : P.Tests) :
    (P.ρ ^ 2 - (1 - P.ρ) ^ 2 * P.t₀ * P.b₀) * P.t₀ =
      P.angular 1 * P.tiltJ ^ 2 := by
  rw [P.tilt_eq,mul_pow,← mul_assoc,P.angular_one g]
  linear_combination - P.ρ ^ 2 * P.t₀ * P.t₀_inv

theorem sq_J :
    (P.b₀ + P.jb * P.jd * P.jw) ^ 2 * P.h₀ - P.eJ * P.jw * P.b₀ =
    ((P.p + P.b) ^ 2 - P.p * P.extraL) * (P.jw ^ 2 * P.b₀ * P.H₀) := by
  have hb : P.b₀ + P.jb * P.jd * P.jw = (P.p + P.b) * P.jw * P.b₀ := by
    rw [← P.b₀_eq]
    linear_combination - P.b₀ * P.jw_eq
  rw [hb,P.eJ_eq,H₀]
  linear_combination (P.extraL * P.h₀ * P.b₀ ^ 2 * P.jw) * P.jw_eq

theorem phi_J (g : P.Tests) :
    phi P.jd P.jb P.jt P.ρ P.jw =
    (P.angular 1 * (P.p + P.t) * P.barrier P.extraL - P.bump P.extraL) *
      (P.tiltJ ^ 2 * P.jw ^ 3 * P.b₀ * P.H₀) := by
  norm_num only [phi,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat]
  change 30 * (P.ρ ^ 2 - (1 - P.ρ) ^ 2 * P.t₀ * P.b₀) * (P.t₀ + P.jt * P.jd * P.jw) *
    ((P.b₀ + P.jb * P.jd * P.jw) ^ 2 * P.h₀ - P.eJ * P.jw * P.b₀) -
    P.tiltJ ^ 2 * (40 - 9 * P.jw) * P.jw * P.b₀ * (P.H₀ + P.lJ * P.jw) = _
  have ht : P.t₀ + P.jt * P.jd * P.jw = P.t₀ * ((P.p + P.t) * P.jw) := by
    rw [← P.t₀_eq]
    linear_combination - P.t₀ * P.jw_eq
  have hl : P.H₀ + P.lJ * P.jw = (P.p + (P.b + P.extraL)) * P.jw * P.H₀ := by
    rw [P.lJ_eq]
    linear_combination - P.H₀ * P.jw_eq
  rw [ht,P.sq_J,hl,show 40 - 9 * P.jw = (40 * P.p - 9) * P.jw by
    linarith only [P.jw_eq],barrier,bump]
  linear_combination
    (P.p + P.t) * P.jw ^ 3 * P.b₀ * P.H₀ * (30 * ((P.p + P.b) ^ 2 - P.p * P.extraL)) *
      P.angle_J g
end
end SPR.N9.Plane.Data
