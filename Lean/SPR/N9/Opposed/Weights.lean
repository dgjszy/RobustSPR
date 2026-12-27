import SPR.N9.Opposed.Jet

/-!
# The five contributions of one physical width at one position
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial

structure Weights where
  u : ℝ
  v : ℝ
  w : ℝ
  x : ℝ
  y : ℝ
  h₀ : 0 ≤ u
  h₁ : 0 ≤ v
  h₂ : 0 ≤ w
  h₃ : 0 ≤ x
  h₄ : 0 ≤ y
  sum : u + v + w + x + y = 1

namespace Weights

variable (m : Weights) (t : ℝ)

def mean := m.v + 2*m.w + 3*m.x + 4*m.y
def base := 2*m.w + 6*m.x + 12*m.y
def last := 6*m.x + 24*m.y
def first := m.mean * t
def second := m.first t ^ 2 - m.base * t^2
def third := (m.last * t^3 - m.first t ^ 3 + 3 * m.first t * m.second t) / 2
def atPoint (z : ℝ) := m.u + m.v*z + m.w*z^2 + m.x*z^3 + m.y*z^4

set_option maxHeartbeats 900000 in
-- Expand the first three derivatives of a general quartic at once.
theorem apply_width {P : ℝ[X]} {v : ℝ} (hp : P.natDegree ≤ 4)
    (hw : ∀ i, 0 ≤ P.coeff i) (hv : 0 < v) (h : 0 < P.eval v) :
    ∃ m : Weights, Jet v (v*t) P (m.first t) (m.second t) (m.third t) ∧
      ∀ z, P.eval (v*z) = P.eval v * m.atPoint z := by
  have dec : P = C (P.coeff 0) + C (P.coeff 1)*X + C (P.coeff 2)*X^2 +
      C (P.coeff 3)*X^3 + C (P.coeff 4)*X^4 := by
    convert P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp) using 1
    simp [Finset.sum_range_succ]
  let a := P.coeff 0
  let b := P.coeff 1
  let c := P.coeff 2
  let d := P.coeff 3
  let e := P.coeff 4
  let s := P.eval v
  change P = C a + C b*X + C c*X^2 + C d*X^3 + C e*X^4 at dec
  have hs : 0 < s := h
  have eq : a/s+b*v/s+c*v^2/s+d*v^3/s+e*v^4/s = 1 := by
    rw [←add_div,←add_div,←add_div,←add_div,div_eq_iff hs.ne',one_mul]
    change _ = P.eval v
    conv => rhs; rw [dec]
    simp
  let m : Weights := ⟨a/s,b*v/s,c*v^2/s,d*v^3/s,e*v^4/s,
    div_nonneg (hw 0) hs.le,div_nonneg (mul_nonneg (hw 1) hv.le) hs.le,
    div_nonneg (mul_nonneg (hw 2) (sq_nonneg v)) hs.le,
    div_nonneg (mul_nonneg (hw 3) (pow_pos hv _).le) hs.le,
    div_nonneg (mul_nonneg (hw 4) (pow_pos hv _).le) hs.le,eq⟩
  refine ⟨m,?_,?_⟩
  · constructor
    · change _ = s * _
      conv => lhs; rw [dec]
      simp [derivative_mul,derivative_pow,first,mean,m]
      field_simp
    · change _ = s * _
      rw [second,sub_sub_cancel]
      conv => lhs; rw [dec]
      simp [derivative_mul,derivative_pow,base,m]
      field_simp
      ring
    change _ = s * _
    have triv : m.first t ^ 3 - 3 * m.first t * m.second t + 2 * m.third t = m.last*t^3 := by
      unfold third
      ring
    rw [triv]
    conv => lhs; rw [dec]
    simp [derivative_mul,derivative_pow,last,m]
    field_simp
    ring
  intro z
  change _ = s * _
  conv => lhs; rw [dec]
  simp [atPoint,m]
  field_simp

end Weights

end
end SPR.N9.Opposed

