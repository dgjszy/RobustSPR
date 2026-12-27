import SPR.N8.Stack.Rates

/-!
# Normalized factors at the second contact and third weak even root
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

def χ (_ : Model A) (u z : ℝ) := (z-u)/(z-A.x)
def ψ (_ : Model A) (u z : ℝ) := (u-z)/(A.x-z)
def rel (_ : Model A) (u : ℝ) := A.S.eval u/A.S.eval A.x
def lateR (u : ℝ) := B.R.val u/B.R.val A.x
def earlyL (u : ℝ) := B.L.val u/B.L.val A.x

theorem χpos {u z : ℝ} (h : A.x < u) (hz : u < z) : 0 < B.χ u z :=
  div_pos (sub_pos.mpr hz) (sub_pos.mpr (h.trans hz))

theorem ψpos {u z : ℝ} (h : A.x < u) (hz : z < A.x) : 0 < B.ψ u z :=
  div_pos (sub_pos.mpr (hz.trans h)) (sub_pos.mpr hz)

theorem χle {u z w : ℝ} (h : A.x < u) (hz : u < z) (ht : z ≤ w) :
    B.χ u z ≤ B.χ u w := by
  rw [χ,χ,div_le_div_iff₀ (sub_pos.mpr (h.trans hz)) (sub_pos.mpr ((h.trans hz).trans_le ht))]
  linarith only [mul_nonneg (sub_pos.mpr h).le (sub_nonneg.mpr ht)]

theorem ψle {u z w : ℝ} (h : A.x < u) (ht : z ≤ w) (hz : w < A.x) :
    B.ψ u z ≤ B.ψ u w := by
  rw [ψ,ψ,div_le_div_iff₀ (sub_pos.mpr (ht.trans_lt hz)) (sub_pos.mpr hz)]
  linarith only [mul_nonneg (sub_pos.mpr h).le (sub_nonneg.mpr ht)]

theorem χdist {u z : ℝ} (h : A.x < u) (hz : u < z) :
    Chord.dist A.x u z = B.χ u z := by
  rw [Chord.dist,abs_sub_comm u,abs_sub_comm A.x,abs_of_pos (sub_pos.mpr hz),
    abs_of_pos (sub_pos.mpr (h.trans hz))]
  rfl

theorem ψdist {u z : ℝ} (h : A.x < u) (hz : z < A.x) :
    Chord.dist A.x u z = B.ψ u z := by
  rw [Chord.dist,abs_of_pos (sub_pos.mpr (hz.trans h)),abs_of_pos (sub_pos.mpr hz)]
  rfl

theorem ψeq {u z t : ℝ} (hz : z < A.x) (ht : B.X * t = u - A.x) :
    B.ψ u z = 1 + B.X / (A.x - z) * t := by
  rw [ψ,div_mul_eq_mul_div,ht]
  have hx := sub_pos.mpr hz
  field_simp
  ring

theorem χeq {u z t : ℝ} (hz : A.x < z) (ht : B.X * t = u - A.x) :
    B.χ u z = 1 - B.X / (z - A.x) * t := by
  rw [χ,div_mul_eq_mul_div,ht]
  have hx := sub_pos.mpr hz
  field_simp
  ring

theorem rel_eq (u : ℝ) :
    B.rel u = B.earlyL u * B.lateR u * B.ψ u A.v ^ 2 * B.ψ u A.u ^ 2 := by
  rw [rel,B.sheet,B.sheet,earlyL,lateR,ψ,ψ]
  rw [mul_div_mul_comm,mul_div_mul_comm,mul_div_mul_comm,mul_div_mul_left _ _ A.pos.ne',
    ← div_pow,← div_pow]
  simp only [← neg_sub u A.v,← neg_sub A.x A.v,← neg_sub u A.u,← neg_sub A.x A.u,neg_div_neg_eq]

end Model

end
end SPR.N8.Stack
