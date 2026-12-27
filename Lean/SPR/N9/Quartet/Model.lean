import SPR.N9.Quartet.Scalar

/-!
# Scalar data extracted from a loss with two unlike final contacts
-/

namespace SPR.N9.Quartet

noncomputable section


namespace Scalar

def value (m p k q a T r : ℝ) :=
  2 * (1 + q) * r + (5 * (m / p) - 1 - 2 * ((m + k) / p) - (m / p) / (1 + a)) * r ^ 2 +
    2 * (1 + 2 * q - k * (1 + q) / m) * r * T

def loose (m p q T r : ℝ) :=
  r * (2 * (1 + p * q) * (1 + p * T / m) + 1 + m / p)

def phi (m p k q a g T r J : ℝ) :=
  (1 + a) * (m / p - g + (m + k) / p + 2 * T + a * J) -
    (m + k) / p * value m p k q a T r + m / p * r ^ 2

end Scalar

/-- All quantities come from common evaluations. The conclusion of the slope
comparison is conditional on paying for its missing slope. -/
structure Model where
  m : ℝ
  p : ℝ
  k : ℝ
  q : ℝ
  g : ℝ
  T : ℝ
  r : ℝ
  J : ℝ
  H : ℝ
  a : ℝ
  mp : 0 < m
  step : p = m + 1
  low : -2 ≤ k
  high : k ≤ 2
  gp : 0 < g
  gq : g < q
  tp : 0 < T
  rp : 0 < r
  limit : r < 1
  hp : 0 < H
  actual : H * r = J
  eq : a = 2 * q - g
  growth : m ^ 2 * g * (1 + T) < (1 + q) * T
  defect : 4 * g * m ^ 2 < (2 - k) * (1 + q)
  cheap : g * q < 2 * (1 + q) * H
  raised : m ≤ 2 → 8 * p ^ 3 * q * g < H * m * (8 + 17 * p * q)
  joint : r < J / (p ^ 2 * q / m) + m * p * (1 + T) * (q - g)
  strict : (1 + a) * (1 + J) < Scalar.value m p k q a T r
  other : (1 + a) * (1 + J) < Scalar.loose m p q T r
  derivative : 0 ≤ m / p - g + 2 * T + a * J / 2 →
    0 < m + k ∧ Scalar.phi m p k q a g T r J < 0

namespace Model

variable (M : Model)

def z := M.m / M.p
def b := (M.m + M.k) / M.p
def A := 1 + M.a
def X := M.g - M.z

theorem pp : 0 < M.p := by linarith only [M.mp,M.step]
theorem qp : 0 < M.q := M.gp.trans M.gq
theorem jp : 0 < M.J := M.actual ▸ mul_pos M.hp M.rp
theorem qa : M.q < M.a := by linarith only [M.eq,M.gq]
theorem ap : 0 < M.a := M.qp.trans M.qa
theorem Ap : 0 < M.A := add_pos zero_lt_one M.ap
theorem zp : 0 < M.z := div_pos M.mp M.pp
theorem zl : M.z < 1 := (div_lt_one M.pp).mpr (by linarith only [M.step])
theorem one : M.z + 1 / M.p = 1 := by
  have hp := M.pp
  unfold z
  field_simp
  linarith only [M.step]

end Model

end
end SPR.N9.Quartet

