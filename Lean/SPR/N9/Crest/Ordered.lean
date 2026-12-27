import SPR.N9.Crest.Peak

/-!
# A scalar condition for the two middle contacts and the first two inequalities
-/
namespace SPR.N9.Crest
noncomputable section

/-- The parameter z can vanish in the preliminary elimination. -/
structure Source where
  a : ℝ
  b : ℝ
  h : ℝ
  k : ℝ
  μ : ℝ
  p : ℝ
  q : ℝ
  c : ℝ
  z : ℝ
  ap : 0 < a
  ab : a < b
  bh : b < h
  h1 : h < 1
  kp : 0 < k
  k1 : k < 1
  mp : 0 < μ
  m1 : μ < 1
  pp : 0 < p
  pq : p < q
  cp : 0 < c
  zz : 0 ≤ z
  high : 1 / 2 < h
  root : q - p < (1 + 2 * q + p * q) * b
  down : fee a k μ h * ((c + h) * (z + b)) < fee a k μ b * ((c + b) * (z + h))

namespace Source
variable (P : Source)
theorem bp : 0 < P.b := P.ap.trans P.ab
theorem hp : 0 < P.h := P.bp.trans P.bh
theorem b1 : P.b < 1 := P.bh.trans P.h1
theorem qp : 0 < P.q := P.pp.trans P.pq
theorem ah : P.a < P.h := P.ab.trans P.bh

def Y := P.k * P.a / (P.b * P.h)
def s := Real.sqrt P.Y
theorem Yp : 0 < P.Y := div_pos (mul_pos P.kp P.ap) (mul_pos P.bp P.hp)
theorem sp : 0 < P.s := Real.sqrt_pos.mpr P.Yp
theorem ss : P.s ^ 2 = P.Y := Real.sq_sqrt P.Yp.le
theorem rel : P.b * P.h * P.s ^ 2 = P.k * P.a := by
  rw [P.ss,Y,mul_div_cancel₀ _ (mul_pos P.bp P.hp).ne']
theorem hs2 : P.h * P.s ^ 2 < 1 := by
  apply lt_of_mul_lt_mul_left _ P.bp.le
  rw [← mul_assoc,P.rel,mul_one]
  exact (mul_lt_of_lt_one_left P.ap P.k1).trans P.ab
theorem hs : P.s * P.h < 1 := by
  have he : (P.s * P.h) ^ 2 < 1 := by
    rw [mul_pow,show P.s ^ 2 * P.h ^ 2 = P.h * (P.h * P.s ^ 2) by ring]
    exact (mul_lt_of_lt_one_right P.hp P.hs2).trans P.h1
  nlinarith only [he,sq_nonneg (P.s * P.h - 1)]

theorem angular {m : ℝ} (hm : 0 < m) (hl : m ≤ 1) (hu : P.μ ≤ m ^ 2) :
    Projection.curve P.h P.s (m ^ 2 * P.b) m * (P.c + P.h) * (P.z + P.b) < P.c - P.z := by
  have ht := (mul_le_of_le_one_left (mul_pos P.sp P.hp).le hl).trans_lt P.hs
  rw [← mul_assoc] at ht
  exact secant P.ap P.ab P.bh P.h1 P.kp P.k1 P.mp hu (pow_le_one₀ hm.le hl)
    ((mul_lt_mul_of_pos_left P.bh (mul_pos hm P.sp)).trans ht) ht P.rel P.cp P.zz P.down
end Source

end
end SPR.N9.Crest
