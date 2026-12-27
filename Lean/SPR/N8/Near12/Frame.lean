import SPR.N8.Band12.Conflict

/-!
# Clearing the near band at one common price
-/

namespace SPR.N8.Head12

noncomputable section

namespace Frame

variable (R : Frame)

/-- Near-band parameters, in the units of e. -/
def N := 1 / R.e
def b₀ := R.N * R.q
def y₀ := R.N * (1 - R.q - R.e)
def T := 1 + R.b₀ * R.V
def I := R.N + R.b₀ * R.V
def nH := 2 * R.B * ((1 + R.V) * R.T * R.N - R.V * R.b₀ * (R.N - R.b₀))
def nD (a : ℝ) := R.N * (2 * a * R.V * (R.I - R.u * R.b₀) - 2 * R.B * (1 + R.V) * (R.N - 1))
def nS (a : ℝ) := R.T * R.nD a + (R.N - 1) * R.nH
def nC (a : ℝ) := R.nH * (R.nS a - R.u * R.b₀ * R.nD a)
def nA (a : ℝ) := R.nS a * ((R.T - R.u * R.b₀) * R.nD a - R.nH * (R.I - R.u * R.b₀))
def nZ (a : ℝ) := (R.N + R.T - R.b₀) * (R.T + R.b₀) * (2 * a) * R.N
def nL (a : ℝ) := 2 * (1 - R.u) * (R.nS a - R.b₀ * R.nD a) * (R.N + R.T) * R.I
def top (a : ℝ) := R.numerator / R.denominator a

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem Np : 0 < R.N := one_div_pos.mpr H.ep
theorem Ne : R.N * R.e = 1 := one_div_mul_cancel H.ep.ne'
theorem Y₀p : 0 < R.y₀ := mul_pos H.Np (by linarith only [H.qe])
theorem b₀p : 0 < R.b₀ := mul_pos H.Np H.qp
theorem b₀1 (h : R.q ≤ R.e) : R.b₀ ≤ 1 :=
  (mul_le_mul_of_nonneg_left h H.Np.le).trans_eq H.Ne

theorem N_eq : 1 + R.b₀ + R.y₀ = R.N := by
  unfold Frame.b₀ Frame.y₀
  linarith only [H.Ne]

theorem T_eq : R.T = R.N * R.t := by
  unfold Frame.T Frame.b₀ Frame.t
  linarith only [H.Ne, congrArg (R.N*·) H.Vq]

theorem I_eq : R.I = R.N * R.i := by
  unfold Frame.I Frame.b₀ Frame.i
  linarith only [congrArg (R.N*·) H.Vq]

theorem ub_eq : R.u * R.b₀ = R.N * R.r := by
  rw [Frame.b₀, mul_left_comm, H.u_eq]

theorem IX : R.I - R.u * R.b₀ = R.N * R.X := by
  rw [H.I_eq, H.ub_eq, Frame.X, mul_sub]

theorem N1 : R.N - 1 = R.N * (1 - R.e) := by rw [mul_sub, mul_one, H.Ne]

theorem nH_eq : R.nH = 2 * R.N ^ 2 * R.numerator := by
  rw [Frame.nH, H.T_eq, Frame.b₀, Frame.numerator]
  ring

theorem nD_eq (a : ℝ) : R.nD a = 2 * R.N ^ 2 * R.denominator a := by
  rw [Frame.nD, H.IX, H.N1, Frame.denominator]
  ring

end Valid

end
end SPR.N8.Head12
