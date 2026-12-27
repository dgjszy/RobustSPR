import SPR.N9.LowJet.Cover

/-!
# Read both terminal gains at the same T
-/
namespace SPR.N9.LowJet
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


/-- The true threshold d and the common small p window. -/
structure Window (T L p x d : ℝ) : Prop where
  xp : 0 < x
  x1 : x ≤ 1
  pp : 0 < p
  p1 : p ≤ 3 / 2
  Lp : Unit L
  enough : x / 2 ≤ p + L * x
  lower : L ≤ T
  upper : T * x ≤ p + L * x
  de : d * (p + x) = (p + 1) * (p + x * L)
  dp : 0 < d

namespace Window
variable {r : ℕ} {T L p x d : ℝ} (w : Window T L p x d)
include w

theorem lower_cell (hr : r = 0 ∨ r = 1) (h : T ≤ d) :
    0 ≤ value (pt T L p x (T / d) 0) (base r) := by
  obtain ⟨y,hy,ey⟩ := segment w.lower h
  have he := cover (u := false) hr hy ⟨w.xp.le,w.x1⟩ w.pp.le w.p1 w.Lp w.enough
  simp only [blend, Bool.false_eq_true, ↓reduceIte] at he
  have hh : 0 ≤ value (pt T L p x 0 0) (cap false r) := by
    refine pull he (add_pos w.pp w.xp) ?_ ?_
    · change L * (p + x) * ((1:ℕ) - y) + (p + (1:ℕ)) * (p + x * L) * y = T * (p + x)
      push_cast
      rw [← w.de,ey]
      ring
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
  simp only [cap,Bool.false_eq_true,↓reduceIte] at hh
  refine pull hh ?_ ?_ ?_
  · change 0 < (p + (1:ℕ)) * (p + x * L)
    push_cast
    rw [← w.de]
    exact mul_pos w.dp (add_pos w.pp w.xp)
  · change T * (p + x) = T / d * ((p + (1:ℕ)) * (p + x * L))
    push_cast
    rw [← w.de,← mul_assoc,div_mul_cancel₀ _ w.dp.ne']
  · intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)

theorem upper_cell (hr : r = 0 ∨ r = 1) (h : d ≤ T) :
    0 ≤ value (pt T L p x 1 0) (base r) := by
  obtain ⟨y,hy,ey⟩ := segment h ((le_div_iff₀ w.xp).mpr w.upper)
  have he := cover (u := true) hr hy ⟨w.xp.le,w.x1⟩ w.pp.le w.p1 w.Lp w.enough
  simp only [blend,↓reduceIte] at he
  have hh : 0 ≤ value (pt T L p x 0 0) (cap true r) := by
    refine pull he (mul_pos (add_pos w.pp w.xp) w.xp) ?_ ?_
    · change (p + (1:ℕ)) * (p + x * L) * x * ((1:ℕ) - y) + (p + x) * (p + x * L) * y =
        T * ((p + x) * x)
      push_cast
      rw [← w.de,ey]
      have hp := w.xp
      field_simp
    · intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
  simp only [cap,↓reduceIte] at hh
  refine pull hh ?_ ?_ ?_
  · norm_num [value,N]
  · exact (one_mul _).symm
  · intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)

theorem covered (hr : r = 0 ∨ r = 1) :
    0 ≤ raw T L p x (min 1 (T / d)) ((r:ℝ) / 4) := by
  have he : 0 ≤ value (pt T L p x (min 1 (T / d)) 0) (base r) := by
    rcases le_total T d with h|h
    · rw [min_eq_right ((div_le_one w.dp).mpr h)]
      exact w.lower_cell hr h
    rw [min_eq_left ((one_le_div w.dp).mpr h)]
    exact w.upper_cell hr h
  unfold base at he
  refine pull (x := pt T L p x (min 1 (T / d)) (r / 4)) he ?_ ?_ ?_
  · norm_num [value,N]
  · change (r:ℝ) = r / 4 * ((4:ℕ):ℝ)
    norm_num
  · intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => first | rfl | exact False.elim (hj rfl)
end Window
end
end SPR.N9.LowJet
