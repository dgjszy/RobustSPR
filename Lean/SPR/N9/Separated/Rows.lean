import SPR.N9.Separated.Family

/-!
# Squared frequency tests on the original ten coefficients

These formulas apply also to weak numerators whose endpoints
might vanish.
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

def E (v : Vec) (t : ℝ) := v 0 - v 2 * t + v 4 * t^2 - v 6 * t^3 + v 8 * t^4
def O (v : Vec) (t : ℝ) := v 1 - v 3 * t + v 5 * t^2 - v 7 * t^3 + v 9 * t^4

def pair (a b : Vec) (t : ℝ) := E b t * E a t + t * O b t * O a t

def Works (K : RawBox 9) (h : ℝ) (b : Vec) : Prop :=
  0 < b 9 ∧ ∀ v ∈ Icc K.lower K.upper, ∀ t : ℝ, 0 ≤ t → 0 < pair (shrink h v) b t

theorem axes {p : ℝ[X]} (hd : p.natDegree ≤ 9) {v : Vec}
    (hc : ∀ i : Fin 10, p.coeff i = v i) (t : ℝ) :
    (evenAxis p).eval t = E v t ∧ (oddAxis p).eval t = O v t := by
  have he : (evenAxis p).natDegree < 5 := Nat.lt_succ_of_le (evenAxis_degree_le hd)
  have ho : (oddAxis p).natDegree < 5 := Nat.lt_succ_of_le (oddAxis_degree_le hd)
  rw [eval_eq_sum_range' he, eval_eq_sum_range' ho]
  norm_num [Finset.sum_range_succ, coeff_evenAxis, coeff_oddAxis]
  have h₀ : p.coeff 0 = v 0 := hc 0
  have h₁ : p.coeff 1 = v 1 := hc 1
  have h₂ : p.coeff 2 = v 2 := hc 2
  have h₃ : p.coeff 3 = v 3 := hc 3
  have h₄ : p.coeff 4 = v 4 := hc 4
  have h₅ : p.coeff 5 = v 5 := hc 5
  have h₆ : p.coeff 6 = v 6 := hc 6
  have h₇ : p.coeff 7 = v 7 := hc 7
  have h₈ : p.coeff 8 = v 8 := hc 8
  have h₉ : p.coeff 9 = v 9 := hc 9
  rw [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
  unfold E O
  constructor <;> ring

theorem identity {a : ℝ[X]} (ha : a.natDegree ≤ 9) (hb : b.natDegree ≤ 9)
    {u v : Vec} (hu : ∀ i : Fin 10, a.coeff i = u i) (hv : ∀ i : Fin 10, b.coeff i = v i)
    (w : ℝ) : Segment.pairing a b w = pair u v (w^2) := by
  rw [pairing_axes, (axes ha hu _).1, (axes ha hu _).2, (axes hb hv _).1, (axes hb hv _).2]
  rfl

theorem Works.solved {h : ℝ} (hh : 0 < h) {v : Vec} (hw : Works K h v) :
    (family K hh).Solved := by
  refine ⟨polynomial (n := 9) v, polynomial_degree v hw.1.ne', ?_⟩
  intro a ha w
  obtain ⟨u, hu, hc⟩ := recover ha
  have hp : 0 < Segment.pairing a (polynomial (n := 9) v) w := by
    rw [identity ha.1.le (polynomial_degree_le v) hc (polynomial_coeff v)]
    exact hw.2 u hu _ (sq_nonneg _)
  change 0 < (Segment.value (polynomial (n := 9) v) (Complex.I * (w : ℂ)) /
    Segment.value a (Complex.I * (w : ℂ))).re
  rw [Segment.real_ratio]
  refine div_pos hp (Complex.normSq_pos.mpr ?_)
  intro hz
  simp [Segment.pairing, hz] at hp

/-- The two quadratic axes of any local polynomial. -/
theorem local_axes {p : ℝ[X]} (hd : p.natDegree ≤ 5) (t : ℝ) :
    (evenAxis p).eval t = p.coeff 0 - p.coeff 2 * t + p.coeff 4 * t^2 ∧
    (oddAxis p).eval t = p.coeff 1 - p.coeff 3 * t + p.coeff 5 * t^2 := by
  have he : (evenAxis p).natDegree < 3 := Nat.lt_succ_of_le (evenAxis_degree_le hd)
  have ho : (oddAxis p).natDegree < 3 := Nat.lt_succ_of_le (oddAxis_degree_le hd)
  rw [eval_eq_sum_range' he, eval_eq_sum_range' ho]
  norm_num [Finset.sum_range_succ, coeff_evenAxis, coeff_oddAxis]
  constructor <;> ring

end
end SPR.N9.Separated
