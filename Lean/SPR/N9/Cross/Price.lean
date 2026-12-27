import SPR.N9.Cross.Center

/-!
# A strict unilateral inequality with an antisymmetric correction
-/

namespace SPR.N9.Cross

noncomputable section

def price (n s t a b B r q H : ℝ) :=
  656 * b ^ 2 + 1120 * (2 * a - r) * b -
    400 * (2 * a ^ 2 - r ^ 2 + s ^ 2 + 2 * (f n a) ^ 2 + (f n B) ^ 2)+
    1120 * B * (n - 4 - 2 * f n b - f n a - (f n a - f n r - s)) + 1120 * b * (H - n)+
    420 * (B ^ 2 - b ^ 2) + 2800 * (B - b) - 4480 * (s - t) - 6720 * (1 - q) / (1 + q)

namespace Domain

variable (C : Domain)

/-- The tangent used here is g² ≥ ag/2-a²/16 at g = a/4. -/
theorem surplus {H r : ℝ} (hr : 1 < r) (ha : r < C.a)
    (hd : 0 < C.p - f C.n r - C.s) (hH : C.Z < H - C.n) :
    0 < price C.n C.s C.t C.a C.b C.B r C.q H := by
  let h := C.p - f C.n r - C.s
  have hh : h ≤ C.p - C.s := by unfold h; linarith only [f_pos C.np hr]
  have h₁ := C.interior hd.le hh
  have hk : (1 + C.a / C.n) * (C.s + h) ≤ C.a - r := by
    unfold h
    rw [add_sub_cancel]
    exact lower C.np hr ha
  have hc : 0 < 1120 * C.b - 600 * C.a := by linarith only [C.ab,C.a₀]
  have h₂ := mul_nonneg hc.le (sub_nonneg.mpr hk)
  have h₃ := square C.np C.Bp
  have h₄ := mul_lt_mul_of_pos_left hH C.b₀
  have h₅ := sq_nonneg (4 * (C.a - r) - C.a)
  unfold bill base at h₁
  unfold price
  unfold h at h₂
  unfold p m at h₁
  unfold p at h₂
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Domain
end
end SPR.N9.Cross

