import SPR.N8.Cap445.Functions
import SPR.N8.Cap445.Sound
import SPR.N8.Cap445.Cases

/-!
# Transferring coefficient signs back through all four denominators
-/

namespace SPR.N8.Cap445

noncomputable section

namespace Chart

/-- The row represents the four scalars with strictly positive denominators. -/
structure Represents (A : Data ℝ) (s t d l : ℝ) : Prop where
  H : 0 < A.H
  Q : 0 < A.Q
  sum : A.S = s * A.H
  prod : A.T = t * A.H
  start : A.d = d * A.H
  weight : A.L = l * A.Q

theorem clear (k : Chart) {A : Data ℝ} {c e z W s t d l : ℝ}
    (p : Represents A s t d l) (hw : 0 < W) (h : 0 ≤ k.gap A c e (z * W) W) :
    0 ≤ score k.shifted c e z s t d l := by
  have hh := p.H
  have hq := p.Q
  dsimp only [gap] at h
  rw [p.sum, p.prod, p.start, p.weight] at h
  have hg : A.H + 4 * (s * A.H) - d * A.H = G s d * A.H := by unfold G; ring
  have ht : t * A.H * A.Q ^ 2 + 2 * (s * A.H) * (l * A.Q) * A.Q + A.H * (l * A.Q) ^ 2 =
      pair s t l * A.H * A.Q ^ 2 := by unfold pair; ring
  have hb : A.H * W ^ 2 + 2 * (s * A.H) * (z * W) * W + t * A.H * (z * W) ^ 2 =
      base s t z * A.H * W ^ 2 := by unfold base; ring
  rw [hg, ht, hb] at h
  cases he : k.shifted
  · rw [he, if_neg (by decide)] at h
    apply nonneg_of_mul_nonneg_right _ (show 0 < A.H ^ 3 * A.Q ^ 3 * W ^ 3 by positivity)
    simp only [score, Bool.false_eq_true, if_false]
    linear_combination h
  · rw [he, if_pos rfl] at h
    apply nonneg_of_mul_nonneg_right _ (show 0 < A.H ^ 2 * A.Q ^ 2 * W ^ 3 by positivity)
    simp only [score, if_true]
    linear_combination h

theorem use_chart {k : Chart} {a c e : ℕ} (hh : k.test a c e = true)
    {u v z s t d l : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) (hz' : z < 1)
    (p : Represents (k.data (a : ℝ) u v) s t d l) :
    0 ≤ score k.shifted c e z s t d l := by
  obtain ⟨j, hj, x, hx, he⟩ := k.stretch hz hz'
  have hp : 0 < (k.pieces : ℝ) := by cases k <;> norm_num [pieces, shifted]
  apply k.clear p (show 0 < k.pieces * (1 + x) by positivity)
  rw [he]
  exact k.verified hh hj hu hv hx

theorem basic {k : Chart} {a c e : ℕ} (ha : (a, c, e) ∈ simple) (hk : k ∈ shiftedRows) :
    k.test a c e = true := by
  have h := List.all_eq_true.mp shifted_pass _ ha
  exact List.all_eq_true.mp h k hk

theorem fine {k : Chart} {a c e : ℕ} (ha : (a, c, e) ∈ refined) (hk : k ∈ originalRows) :
    k.test a c e = true := by
  have h := List.all_eq_true.mp refined_pass _ ha
  exact List.all_eq_true.mp h k hk

end Chart

end
end SPR.N8.Cap445
