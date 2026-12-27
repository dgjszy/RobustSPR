import SPR.N9.FourValues.Diagonal

/-!
# A rank bound in the original endpoint values and derivatives

Both indices may traverse any collection of physical pins. At coinciding
positions use the derivative from the first pin. A common weak quotient
guarantees agreement even if the indices themselves are different.
-/
namespace SPR.N9.FourValues
noncomputable section
open Shift Polynomial SPR.General.RadiusBound SixValues

/-- A position with its region and choice of pin. -/
structure Site (D : Data) where
  cell : ℕ
  high : Bool
  pin : Pin D cell high

namespace Site
variable {D : Data}

def mark {r : ℕ} {b : Bool} (a : Pin D r b) : Site D := ⟨r,b,a⟩

def t (a : Site D) := a.pin.t

/-- All entries use only the physical frequency and true axis values and jets. -/
def entry (a b : Site D) : ℝ :=
  if a.t = b.t then speed a.pin else (truePoint a.pin).slope (truePoint b.pin)

theorem symmetric_kernel (z : Fin 4 → ℝ) (V : ℝ[X]) (x y : ℝ) :
    kernel z V x y = kernel z V y x := by
  unfold kernel
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem scaled (h : D.Valid) (a b : Site D) :
    Xval D a.t * a.entry b * Xval D b.t =
    (D.P true).coeff 4 * kernel (roots D) (D.P false) a.t b.t := by
  unfold entry
  split
  next he =>
    rw [← he]
    exact diagonal h a.pin
  next he =>
    rcases lt_or_gt_of_ne he with h₁ | h₁
    · exact divided h (live_pin h a.pin) (live_pin h b.pin) h₁
    have hr := divided h (live_pin h b.pin) (live_pin h a.pin) h₁
    have hs : (truePoint a.pin).slope (truePoint b.pin) =
        (truePoint b.pin).slope (truePoint a.pin) := by
      unfold Point.slope
      rw [← neg_sub (truePoint a.pin).y,← neg_sub (truePoint a.pin).t,neg_div_neg_eq]
    rw [hs,symmetric_kernel]
    convert! hr using 1
    unfold t truePoint
    ring

def basis (a : Site D) (k : Fin 4) :=
  (nodeOmit (roots D) k).eval a.t / Xval D a.t

theorem expansion (h : D.Valid) (a b : Site D) :
    a.entry b = ∑ k, a.basis k *
      ((D.P true).coeff 4 * weight (roots D) (D.P false) k * b.basis k) := by
  have ha : Xval D a.t ≠ 0 := (a.pin.sign true).ne
  have hb : Xval D b.t ≠ 0 := (b.pin.sign true).ne
  apply mul_left_cancel₀ ha
  apply mul_right_cancel₀ hb
  rw [scaled h,kernel,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold basis
  field_simp

def block {n m : ℕ} (u : Fin n → Site D) (v : Fin m → Site D) :=
  Matrix.of fun i j => (u i).entry (v j)

/-- No inversion of a particular submatrix is required. -/
theorem rank (h : D.Valid) {n m : ℕ} (u : Fin n → Site D) (v : Fin m → Site D) :
    (block u v).rank ≤ 4 := by
  let B := Matrix.of fun i k => (u i).basis k
  let T := Matrix.of fun k j =>
    (D.P true).coeff 4 * weight (roots D) (D.P false) k * (v j).basis k
  have he : block u v = B * T := by
    ext i j
    rw [Matrix.mul_apply]
    exact expansion h (u i) (v j)
  rw [he]
  exact (Matrix.rank_mul_le_left B T).trans (B.rank_le_card_width.trans (Fintype.card_fin 4).le)

theorem five (h : D.Valid) (u v : Fin 5 → Site D) : (block u v).det = 0 := by
  by_contra he
  have hu := (Matrix.isUnit_iff_isUnit_det (block u v)).mpr (isUnit_iff_ne_zero.mpr he)
  have hr := rank h u v
  rw [Matrix.rank_of_isUnit _ hu,Fintype.card_fin] at hr
  exact (by decide : ¬ (5 ≤ 4)) hr

end Site
end
end SPR.N9.FourValues
