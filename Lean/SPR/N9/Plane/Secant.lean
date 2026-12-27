import SPR.N9.Plane.Gap
import SPR.N9.Plane.Slopes

/-!
# Eliminate the orientation of the two auxiliary positions
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

def angular (m : ℝ) :=
  (2 * m * P.ρ - m ^ 2 - m ^ 2 * P.ρ ^ 2 * (P.b + P.t) + m ^ 4 * P.ρ ^ 2 * P.b * P.t) /
    ((1 - m ^ 2 * P.b) * (1 - m * P.ρ * P.t) ^ 2)

theorem clear {T B U V N x : ℝ} (hb : 0 < B) (hu : 0 < U) (hv : 0 < V)
    (e : T * V = B * U + x * N) :
    T / U = B / V * (1 + x * (N / (B * U))) := by
  rw [← mul_div_assoc,← div_self (mul_pos hb hu).ne',← add_div,div_mul_div_comm,
    ← e]
  field_simp

theorem secant_eq (g : P.Tests) {m : ℝ} (h : P.Range m) :
    P.R m P.t = P.R m P.b * (1 + (P.t - P.b) * P.angular m) := by
  have h₁ := single P.bp P.b1 h.sq1
  have h₂ := h.root g P.bp P.b1
  have h₃ := h.root g P.tp P.t1
  unfold R angular
  apply clear h₁ (pow_pos h₃ 2) (pow_pos h₂ 2)
  ring

theorem divided {f : ℝ → ℝ} {a : ℝ} (hf : 0 < f P.b)
    (he : f P.t = f P.b * (1 + (P.t - P.b) * a))
    (hs : P.falls (fun x => f x * ((P.c + x) / (P.z + x)))) :
    a * (P.c + P.t) * (P.z + P.b) < P.c - P.z := by
  have ht := add_pos P.zp P.tp
  have hb := add_pos P.zp P.bp
  rw [falls,he] at hs
  field_simp at hs
  apply lt_of_mul_lt_mul_left _ (mul_pos hf (sq_pos_of_ne_zero
    (sub_ne_zero.mpr P.bt.symm))).le
  linarith only [hs]

namespace Tests
variable {P} (g : P.Tests) {m Z C : ℝ}
include g

theorem angle (h : P.Range m) : P.angular m * (P.c + P.t) * (P.z + P.b) < P.c - P.z :=
  P.divided (P.Rp g h P.bp P.b1) (P.secant_eq g h) (g.slope₁ h)

theorem tilted (h : P.Range m) (d : P.Gap Z C) (hz : 0 ≤ Z) :
    P.angular m * (C + P.t) * (Z + P.b) < C - Z := by
  have ht := add_pos (hz.trans_lt d.pos) P.tp
  have hb := add_pos_of_nonneg_of_pos hz P.bp
  have hh := mul_lt_mul_of_pos_right (g.angle h) (mul_pos ht hb)
  have he := d.slope (add_nonneg hz P.tp.le) hb
  apply lt_of_mul_lt_mul_right _ (mul_pos (add_pos P.cp P.tp) (add_pos P.zp P.bp)).le
  linarith only [hh,he]
end Tests
end Data

end
end SPR.N9.Plane
