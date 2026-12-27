import SPR.N9.Jump.Coordinates

/-!
# Read the second finite difference through the projective coordinate
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Jump
variable (P : Data)

def waveJ (y : ℝ) :=
  (1 - y) * (P.ZJ + P.jd * (P.ZJ + P.UJ) * y) * (1 + (1 - P.ρ) * P.jd * y) ^ 2 *
    (1 + (1 - P.ρ ^ 2) * P.jd * y)

theorem waveJ_eq {x : ℝ} (hx : x < 1) :
    P.waveJ (P.rel x) = (P.UJ / P.h) * ((P.z₂ + x) * ((P.h - x) * P.wave x)) := by
  have hi := sub_pos.mpr hx
  have hh := P.hp
  have hv : 1 - P.rel x = (P.h - x) / (P.h * (1 - x)) := by
    have hu := sub_pos.mpr P.h1
    rw [rel,jd]
    field_simp
    ring
  have he (a : ℝ) : 1 + (1 - a) * P.jd * P.rel x = (1 - a * x) / (1 - x) := by
    rw [mul_assoc,mul_comm P.jd,rel,div_mul_cancel₀ _ P.jdp.ne']
    field_simp
    ring
  have hz : P.ZJ + P.jd * (P.ZJ + P.UJ) * P.rel x = (P.z₂ + x) * P.UJ / (1 - x) := by
    rw [mul_comm P.jd,mul_assoc _ P.jd,mul_comm P.jd,rel,
      div_mul_cancel₀ _ P.jdp.ne',← P.z₂_eq]
    field_simp
    ring
  rw [waveJ,hv,hz,he,he,wave]
  field_simp

theorem fall_formula (Z M s u B T : ℝ) :
    (T - B) * fall Z M s u B T =
    (1 - B) * (Z + M * B) * (1 + s * B) ^ 2 * (1 + u * B) -
      (1 - T) * (Z + M * T) * (1 + s * T) ^ 2 * (1 + u * T) := by
  norm_num only [fall,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat]
  ring

theorem jump_j :
    (P.jt - P.jb) * Jump.j P.jd P.jb P.jt P.ρ P.jw = P.waveJ P.jb - P.waveJ P.jt := by
  norm_num only [Jump.j,Cross.Cone.N,Nat.cast_one,Nat.cast_ofNat]
  exact fall_formula P.ZJ (P.jd * (P.ZJ + P.UJ)) ((1 - P.ρ) * P.jd)
    ((1 - P.ρ ^ 2) * P.jd) P.jb P.jt

theorem j_neg (r : P.JumpTests) : Jump.j P.jd P.jb P.jt P.ρ P.jw < 0 := by
  have ht : 0 < (P.t - P.b) * (P.jt - P.jb) := by
    rcases P.bt.lt_or_gt with h|h
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (P.rel_order h P.t1))
    exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (P.rel_order h P.b1))
  apply neg_of_mul_neg_right _ ht.le
  rw [mul_assoc,P.jump_j,jb,jt,P.waveJ_eq P.b1,P.waveJ_eq P.t1]
  have he := mul_pos (div_pos P.UJp P.hp) r.rise
  linarith only [he]
end
end SPR.N9.Plane.Data
