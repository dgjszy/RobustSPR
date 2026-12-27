import SPR.N9.Quiet.Scale

/-!
# Translate the nonnegative determinant back to the two strict gain inequalities
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Quiet
variable (P : Data)

def qA := P.quietC 1 * (P.quietZ 1 + P.b + P.h) + P.b * P.h -
  ((P.quietZ 0 - P.quietZ 1) - (P.quietC 0 - P.quietC 1))
def qB := P.quietC 0 - P.quietZ 0
def qN (r K : ℝ) := K * (P.quietZ 0 + r)
def qG (r K : ℝ) := (P.p + r) * (P.quietC 0 + r) + K * (P.quietZ 0 - P.quietZ 1)

theorem qW_eq : P.qu * P.qv = (P.quietZ 0 - P.quietZ 1) * P.qf := by
  linarith only [P.quietZ_scale 0,P.quietZ_scale 1]
theorem qV_eq : P.qV = (P.quietC 0 - P.quietC 1) * P.qf := by
  linarith only [P.quietC_scale 0,P.quietC_scale 1]
theorem qC_eq : P.qc = P.quietC 0 * P.qf := by
  linarith only [P.quietC_scale 0]
theorem qZ_eq : P.qu * P.qz = P.quietZ 0 * P.qf := by
  linarith only [P.quietZ_scale 0]

theorem lower {K k r : ℝ}
    (ht : 0 ≤ det P.p P.b P.h r P.qi k (P.qu * P.qz) (P.qu * P.qv) P.qc P.qV P.qf)
    (hk : k = 4 * P.qi ^ 2 * K) : P.qB * P.qG r K ≤ P.qA * P.qN r K := by
  norm_num only [det,Cross.Cone.N,Nat.cast_ofNat] at ht
  rw [P.qW_eq,P.qV_eq,P.qC_eq,P.qZ_eq,hk] at ht
  have hh := P.qip
  have hf := P.qfp
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_left _ (show 0 < 4 * P.qi ^ 2 * P.qf ^ 3 by positivity)
  rw [qB,qG,qA,qN]
  linarith only [ht]

namespace Ridge
variable {P} (g : P.Ridge)
include g

theorem z_unit : 0 ≤ P.quietZ 1 := by
  have h := certified check_zero P.pp P.pq P.bp P.bh g.high.le P.h1.le
  norm_num only [raw,Cross.Cone.N,Nat.cast_ofNat,Nat.cast_one,↓reduceIte] at h
  change 0 ≤ P.qz - P.qv at h
  apply nonneg_of_mul_nonneg_left _ P.qap
  apply nonneg_of_mul_nonneg_left _ P.qdp
  rw [← P.qz_eq,mul_one]
  exact h

theorem det_zero :
    P.qB * P.qG 0 (P.G * ((3 * P.q + 2 * P.p) / 4)) ≤
    P.qA * P.qN 0 (P.G * ((3 * P.q + 2 * P.p) / 4)) := by
  have h := certified check_left P.pp P.pq P.bp P.bh g.high.le P.h1.le
  norm_num only [raw,Cross.Cone.N,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,↓reduceIte] at h
  apply P.lower (k := P.qj * (3 * P.q + 2 * P.p)) h
  rw [P.qj_eq]
  ring

theorem det_right :
    P.qB * P.qG P.b (P.G * (P.q + P.b)) ≤ P.qA * P.qN P.b (P.G * (P.q + P.b)) := by
  have h := certified check_right P.pp P.pq P.bp P.bh g.high.le P.h1.le
  norm_num only [raw,Cross.Cone.N,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,↓reduceIte] at h
  apply P.lower (k := 4 * P.qj * (P.q + P.b)) h
  rw [P.qj_eq]
  ring
end Ridge
end
end SPR.N9.Plane.Data
