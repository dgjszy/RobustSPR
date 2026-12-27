import SPR.N8.AngularTables33.Interpret
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Restoring the quadratic parameter and the closed endpoint
-/

namespace SPR.N8.AngularTables33

noncomputable section

open Certificate Lean.Grind.CommRing SPR.N6.Tail.ExprValue
open scoped Panels


private theorem quadratic (z C H w u e f t : ℝ) :
    expression z C H w u e (f * t) =
      (1 - t) ^ 2 * expression z C H w u e 0 +
      t * (1 - t) * (expression z C H w u (2 * e) f - expression z C H w u e 0-
        expression z C H w u e f) + t ^ 2 * expression z C H w u e f := by
  simp only [expression]
  generalize (1 + z + C) * (C + w) = J
  generalize C * (C + H) * (1 + C + H) = X
  generalize C + w * H = Y
  generalize 2 * J + ((z + H) * u * (1 + z + C) + 2 * z * C) * w = T
  generalize C * z * w = d
  ring

def raw (D b H w u t : ℝ) :=
  let z := (1 - D) * b
  let C := z + D
  expression z C H w u (C * (1 + z + C) + (1 + z) * z) (z * C * (1 + z + C) * t)

theorem raw_nonneg (a : Bool) {D b H w t : ℝ} (hd : 0 < D) (hd' : D < 1)
    (ha : if a then 1 / 2 ≤ D else D < 1 / 2)
    (hb : 0 < b) (hb' : b < 1) (hh : 0 < H) (hh' : H < 1)
    (hw : 0 < w) (hw' : w < 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ raw D b H w (if a then 1 else 2 * D) t := by
  obtain ⟨h₁, h₂, h₃⟩ := controls_nonneg a hd hd' ha hb hb' hh hh' hw hw'
  simp only [raw]
  rw [quadratic]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h₁)
    (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) h₂)) (mul_nonneg (sq_nonneg _) h₃)

theorem raw_closed {D b H w t : ℝ} (hd : 0 < D) (hd' : D < 1)
    (hb : 0 < b) (hb' : b ≤ 1) (hh : 0 < H) (hh' : H < 1)
    (hw : 0 < w) (hw' : w < 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ raw D b H w (2 * min D (1 / 2)) t := by
  let f := fun y => raw D y H w (2 * min D (1 / 2)) t
  have hc : Continuous f := by
    unfold f raw expression
    fun_prop
  have hu : Set.Ioo 0 1 ⊆ {y | 0 ≤ f y} := by
    intro y hy
    change 0 ≤ raw D y H w (2 * min D (1 / 2)) t
    rcases lt_or_ge D (1 / 2) with h|h
    · rw [min_eq_left h.le]
      exact raw_nonneg false hd hd' h hy.1 hy.2 hh hh' hw hw' ht ht'
    · rw [min_eq_right h, show 2 * (1 / 2:ℝ) = 1 by norm_num]
      exact raw_nonneg true hd hd' h hy.1 hy.2 hh hh' hw hw' ht ht'
  have he := closure_minimal hu (isClosed_le continuous_const hc)
  rw [closure_Ioo zero_ne_one] at he
  exact he ⟨hb.le, hb'⟩

end
end SPR.N8.AngularTables33
