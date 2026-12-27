import SPR.N10.Sparse.Stability
import SPR.General.Pole.Supports

/-!
# Ten positive frequencies rule out a common decic numerator

A strict solution has nonnegative coefficients and positive leading
coefficient. Linear elimination on ten physical corner tests is already
inconsistent with those necessary signs.
-/

namespace SPR.N10.Sparse

open Polynomial General General.RadiusBound

/-- Ordinary cleared real part at squared frequency t. -/
noncomputable def row (x : Fin 11 → ℝ) (u v : Bool) (t : ℝ) : ℝ :=
  realPart x t * realPart (endpoints u v) t + t * imagPart x t * imagPart (endpoints u v) t

private theorem tested {b : ℝ[X]} (hd : b.natDegree = 10)
    (h : ∀ a, box.Contains a → ∀ w : ℝ, 0 < ratioRe a b w)
    (u v : Bool) (t : ℝ) (ht : 0 < t) : 0 < row (vec b) u v t := by
  obtain ⟨a, ha, hc⟩ := member u v
  have hp := (Segment.frequencySPR_iff_pairing_pos (stable _ ha)).mp
    (h _ ha) (Real.sqrt t)
  rwa [pairing_axes, Real.sq_sqrt ht.le, eval_even hd.le, eval_odd hd.le,
    eval_even ha.2.1.le, eval_odd ha.2.1.le, hc] at hp

set_option maxHeartbeats 3000000 in
-- Ten rational rows across two widely separated scales give large integer pivots.
private theorem elimination (x : Fin 11 → ℝ) (hp : ∀ j, 0 ≤ x j)
    (h : ∀ (u v : Bool) (t : ℝ), 0 < t → 0 < row x u v t) : False := by
  have a := h false false (6/1000) (by norm_num)
  have b := h true false (994/1000) (by norm_num)
  have c := h true true (16012/1000) (by norm_num)
  have d := h false true 100 (by norm_num)
  have e := h false true 8000 (by norm_num)
  have f := h true false 996000000000 (by norm_num)
  have g := h true false 1600000000000 (by norm_num)
  have r := h true true 16999600000000 (by norm_num)
  have s := h false true 256029000000000 (by norm_num)
  have t := h false false 271969000000000 (by norm_num)
  simp [row, realPart, imagPart, endpoints] at a b c d e f g r s t
  norm_num at a b c d e f g r s t
  linarith only [a, b, c, d, e, f, g, r, s, t, hp 0, hp 1, hp 2, hp 3, hp 4,
    hp 5, hp 6, hp 7, hp 8, hp 9, hp 10]

/-- The original degree-ten synthesis problem fails on this box. -/
theorem excludes : ¬ box.Solvable := by
  rintro ⟨b, hd, hb⟩
  obtain ⟨a, ha, _⟩ := member false false
  have hne : b ≠ 0 := by
    rintro rfl
    simp at hd
  have hp : ∀ j, 0 ≤ (vec b) j := fun j ↦
    Pole.coeff_nonneg ha.1 ha.2.1 (stable a ha) hd hne (hb a ha) j
  exact elimination _ hp (tested hd hb)

end SPR.N10.Sparse
