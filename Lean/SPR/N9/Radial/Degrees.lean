import SPR.N9.Radial.Return

/-!
# Rules for reading total degree from homogeneous expressions
-/
namespace SPR.N9.Radial
noncomputable section

namespace Homogeneous
open Cross.Cone

def atScale (c : ℝ) (n : ℕ) (x : ℝ) := c^n * x
variable (c : ℝ) (m n : ℕ) (x y : ℝ)

theorem product :
    atScale c n x * atScale c m y = atScale c (n+m) (x*y) := by
  unfold atScale
  rw [pow_add]
  ring

theorem power : atScale c n x ^ m = atScale c (n*m) (x^m) := by
  unfold atScale
  rw [mul_pow,pow_mul]

theorem sum : atScale c n x + atScale c n y = atScale c n (x+y) :=
  (mul_add _ _ _).symm

theorem diff : atScale c n x - atScale c n y = atScale c n (x-y) :=
  (mul_sub _ _ _).symm

theorem productNat (r : ℕ) :
    atScale c n x * N r = atScale c n (x*N r) := mul_assoc _ _ _

theorem natProduct (r : ℕ) :
    N r * atScale c n x = atScale c n (N r*x) := mul_left_comm _ _ _

end Homogeneous

end
end SPR.N9.Radial
