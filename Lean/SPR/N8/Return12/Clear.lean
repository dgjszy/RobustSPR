import SPR.N8.Return12.First

/-!
# The common positive denominator of the six - variable expression
-/

namespace SPR.N8.Return12

noncomputable section

namespace Frame

variable (R : Frame)

def I := R.b + R.e
def N := R.I + R.b * R.Z
def X := 1 + R.t
def V := 1 + R.t * R.I
def A₀ := 4 * R.b * R.b * (1 + R.Z)
def A := R.b * R.b * (1 + R.Z) * (1 + R.e) + 3 * R.I * (R.b * (1 + R.Z) + R.e)
def B := R.b * (1 + R.Z) * (R.X * R.N - R.V * R.σ)
def scale := 2 * R.A₀ * R.I ^ 3 * R.X ^ 2 * R.N

end Frame

namespace Valid

open Frame
variable {R : Frame} (H : Valid R)
include H

theorem Ip : 0 < R.I := add_pos H.bp H.ep
theorem Np : 0 < R.N := add_pos H.Ip (mul_pos H.bp H.Zp)
theorem Xp : 0 < R.X := add_pos one_pos H.tp
theorem scale_pos : 0 < R.scale := by
  have hb := H.bp
  have hz := H.Zp
  have hi := H.Ip
  have hn := H.Np
  have hx := H.Xp
  unfold scale A₀
  positivity

theorem Ii : R.I * R.i = 1 := by
  rw [I, add_mul, H.b_i, H.e_i, Frame.r]
  ring

theorem bI : R.b = R.I * R.r := by rw [← H.b_i, ← mul_assoc, mul_comm R.I, mul_assoc, H.Ii, mul_one]
theorem bZ : R.b * R.Z = R.I * R.z := by rw [H.bI, mul_assoc, mul_comm R.r, H.Z_r]
omit H in
theorem Ne : R.b * (1 + R.Z) + R.e = R.N := by unfold N I;ring
theorem NI : R.N = R.I * R.n := by rw [N, H.bZ, Frame.z];ring

theorem XI : R.X * (1 - R.v)=1 - R.i := by
  rw [X, add_mul, one_mul, Frame.t, div_mul_cancel₀ _ (sub_pos.mpr H.v1).ne']
  ring

theorem I₀ : R.I - 1 = R.I * R.X * (1 - R.v) := by
  rw [mul_assoc, H.XI, mul_sub, mul_one, H.Ii]

theorem VI : R.V = R.I * R.X * R.v := by
  have h := H.I₀
  unfold V X
  unfold X at h
  linarith only [h]

theorem UI : R.U = R.v * R.r * R.I * R.X := by
  rw [U, div_eq_iff (mul_pos H.ip (sub_pos.mpr H.v1)).ne']
  convert congrArg (fun x => R.v * R.r * x) H.XI.symm using 1
  · ring
  · linarith only [congrArg (fun x => R.v * R.r * x * R.X * (1 - R.v)) H.Ii]

theorem BI : R.B = R.I * R.X * R.N * R.D := by
  have he : R.b * (1 + R.Z) = R.I * (R.n - R.ξ) := by rw [H.bI, mul_assoc, H.zxi]
  rw [B, he, H.VI, H.NI, σ, D]
  ring

theorem AI : R.A = R.A₀ * R.a := by
  have he : R.b * R.b * (1 + R.Z) * R.cost = R.I * R.N := by
    rw [H.bI, H.NI, cost]
    have hr := H.rp
    have hx := sub_pos.mpr H.ξn
    field_simp
    linarith only [congrArg (fun x => R.I ^ 2 * R.n * x) H.zxi]
  rw [A, Ne, A₀, Frame.a]
  linarith only [he]

end Valid

end
end SPR.N8.Return12
