import SPR.N8.Far12.Frame

/-!
# Ratios of the two cleared numerators and denominators
-/

namespace SPR.N8.Head12

noncomputable section

namespace Chart.Fits

variable {R : Frame} {C : Chart} (p : C.Fits R) (H : Valid R)
include p H

omit H in
theorem Up : 0 < C.U := mul_pos (by norm_num) p.Np

omit H in
theorem v0 : 0 ≤ C.v := by
  unfold v
  split
  · exact zero_le_one
  · exact p.z0

omit H in
theorem v1 : C.v ≤ 1 := by
  unfold v
  split
  · exact le_rfl
  · exact p.z1 (by simp_all)

theorem leq : C.L = C.N * R.d := by
  rw [L, p.ve, p.qe, mul_left_comm, H.Vq]
theorem ieq : C.I = C.N * R.i := by
  rw [I, p.leq H, Frame.i, mul_add, mul_one]
theorem teq : C.T = C.N * R.t := by
  rw [T, p.leq H, p.ee, Frame.t, mul_add]
theorem bq : C.b * C.Q = C.U * C.N * R.r := by
  rw [p.be, p.qe, ← H.u_eq]
  ring
theorem xeq : C.X = C.U * C.N * R.X := by
  rw [X, p.ieq H, p.bq H, Frame.X]
  ring
theorem xp : 0 < C.X := by
  rw [p.xeq H]
  exact mul_pos (mul_pos p.Up p.Np) H.Xp

theorem h_eq : C.H = C.U * C.N ^ 2 * (if C.right then R.H₁ else R.H₀) := by
  rw [Chart.H, p.be, p.qe, p.teq H, p.ieq H, p.leq H]
  unfold Frame.H₀ Frame.H₁
  split <;> ring

theorem d_eq : C.D = C.U * C.N ^ 2 * (if C.right then R.D₁ else R.D₀) := by
  rw [D, p.xeq H, p.be, p.qe, p.ee, p.ve, p.ieq H]
  unfold Frame.D₀ Frame.D₁
  split <;> ring

theorem dp : 0 < C.D := by
  rw [p.d_eq H]
  refine mul_pos (mul_pos p.Up (pow_pos p.Np _)) ?_
  split
  · exact H.D₁_pos
  · exact H.D₀_pos (p.side (by simp_all))

theorem gG : R.g < C.G := by
  rw [G, p.h_eq H, p.d_eq H, mul_div_mul_left _ _ (mul_pos p.Up (pow_pos p.Np 2)).ne']
  split
  · exact H.cap_right
  · exact H.cap_left (p.side (by simp_all))

end Chart.Fits

end
end SPR.N8.Head12
