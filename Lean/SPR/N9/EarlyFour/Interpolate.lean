import SPR.N9.SlopeDrop.Physical

/-!
# Four early roots with two prescribed contacts

Keep the quartic monic. Its first-order data at a and b give its
deficit from the monic double square at any point, including zero.
-/
namespace SPR.N9.EarlyFour
noncomputable section
set_option maxRecDepth 3500

def value (r s p q t : ℝ) := (t - r) * (t - s) * (t - p) * (t - q)

def slope (r s p q t : ℝ) :=
  ((t - r) + (t - s)) * ((t - p) * (t - q)) + ((t - r) * (t - s)) * ((t - p) + (t - q))

def leg (d u f j : ℝ) := u * d * j - (d - 2 * u) * f

set_option maxHeartbeats 1400000 in
-- Normalize the quartic and its two jets with all roots symbolic.
theorem hermite (r s p q a b z : ℝ) :
    (b - a)^3 * ((a - z)^2 * (b - z)^2 - value r s p q z) =
      (b - z)^2 * leg (b - a) (a - z) (value r s p q a) (slope r s p q a) -
      (a - z)^2 * leg (a - b) (b - z) (value r s p q b) (slope r s p q b) := by
  unfold value slope leg
  ring

def cover (c e t : ℝ) := t * (c - t) * (e - t)

def jet (c e t : ℝ) := (c - t) * (e - t) - t * ((c - t) + (e - t))

def left (a b c A B M : ℝ) := (c - a) * A * M - (c - b) * (A - B)

def right (a b c A B N : ℝ) := (c - a) * (A - B) - (c - b) * B * N

def rebate (a b c e z A B : ℝ) :=
  z * (e - z) * ((c - a) * (b - z) * A - (c - b) * (a - z) * B)

def budget (a b c e z A B M N : ℝ) :=
  (e - a) * a * (a - z) * (b - z)^2 * left a b c A B M +
  (b - e) * b * (b - z) * (a - z)^2 * right a b c A B N +
    (b - a)^2 * rebate a b c e z A B

set_option maxHeartbeats 1400000 in
-- Normalize the quartic and its two jets with all roots symbolic.
theorem account (a b c e z A B M N : ℝ) :
    (b - z)^2 * ((a - z) * (cover c e a * M - (b - a) * jet c e a) * A +
      ((b - a) - 2 * (a - z)) * cover c e a * A) +
    (a - z)^2 * ((b - z) * (cover c e b * N - (b - a) * jet c e b) * B +
      ((b - a) + 2 * (b - z)) * cover c e b * B) =
      budget a b c e z A B M N := by
  unfold cover jet budget left right rebate
  ring

set_option maxHeartbeats 1400000 in
-- Normalize the quartic and its two jets with all roots symbolic.
theorem balance {a b c e r s p q A B M N : ℝ}
    (ha : value r s p q a = -cover c e a * A)
    (hb : value r s p q b = -cover c e b * B)
    (hm : (b - a) * slope r s p q a = (cover c e a * M - (b - a) * jet c e a) * A)
    (hn : (b - a) * slope r s p q b = (cover c e b * N - (b - a) * jet c e b) * B)
    (z : ℝ) :
    (b - a)^3 * ((a - z)^2 * (b - z)^2 - value r s p q z) =
      budget a b c e z A B M N := by
  rw [hermite,ha,hb,← account]
  unfold leg
  rw [mul_assoc (a - z) (b - a),hm,← neg_sub b a,mul_assoc (b - z) (-(b - a)),neg_mul (b - a),hn]
  generalize cover c e a = f
  generalize cover c e b = g
  generalize jet c e a = j
  generalize jet c e b = k
  ring

end
end SPR.N9.EarlyFour
