import SPR.N9.Projection.Ridge

/-!
# Two specialized projections at the peak and the unit scale
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Projection
variable (P : Data)

def angleAt (H : ℝ) :=
  (P.Y * (1 - H) - (1 - P.s) ^ 2 / (1 - P.b)) / (1 - P.s * H) ^ 2

theorem proj_one : P.proj 1 = P.angleAt P.h := by
  simp only [proj,curve,angleAt,P.ss,one_pow,mul_one,one_mul,mul_comm P.h P.s]

theorem same_gap : P.Gap P.z P.c := ⟨le_rfl,le_rfl⟩

namespace Ridge
variable {P} (g : P.Ridge)
include g

theorem proj_peak : P.proj P.s = P.Y / (1 - P.h * P.Y) := by
  have hi : P.s ^ 2 * P.b < 1 := (mul_lt_of_lt_one_left P.bp
    (P.ss.trans_lt g.Y1)).trans P.b1
  rw [proj,peak hi g.hs1,P.ss]

theorem peak_angle {Z C : ℝ} (hm : P.μ ≤ P.Y) (hz : 0 ≤ Z) (h : P.Gap Z C) :
    P.Y * (C * (Z + P.b + P.h) + P.b * P.h) < C - Z := by
  have hs : P.Range P.s := ⟨P.sp,g.s1.le,hm.trans P.ss.ge⟩
  have he := g.projected hs le_rfl hz h
  have ht := g.hs1
  rw [P.ss] at ht
  rw [g.proj_peak,div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (sub_pos.mpr ht)] at he
  linarith only [he]

theorem outer_angle {Z C : ℝ} (hz : 0 ≤ Z) (h : P.Gap Z C) :
    P.angleAt P.h * (C + P.h) * (Z + P.b) < C - Z :=
  P.proj_one ▸ g.projected P.at_one g.s1.le hz h

theorem inner_angle {Z C : ℝ} (hm : P.Y < P.μ) (hz : 0 ≤ Z) (h : P.Gap Z C) :
    P.proj (Real.sqrt P.μ) * (C + P.h) * (Z + P.b) < C - Z := by
  have hs : P.Range (Real.sqrt P.μ) := ⟨Real.sqrt_pos.mpr P.mp,
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using P.m1.le⟩),
    (Real.sq_sqrt P.mp.le).ge⟩
  exact g.projected hs (Real.sqrt_le_sqrt hm.le) hz h
end Ridge
end
end SPR.N9.Plane.Data
