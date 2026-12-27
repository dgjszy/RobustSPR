import SPR.N8.Obstruction.Bands
import SPR.N8.Obstruction.Extraction
import SPR.N8.Obstruction.Ray

/-!
# Finite algebraic systems for the remaining octic cases

The unknowns are interval endpoints, fourteen band roots, the coefficients
of the reference, ordered positive squared frequencies, signed heights and
at most eight recursive factors for each of the four spectra. The discrete
indices lie in the three explicit cut lists. There is no failed-box premise,
no universal frequency condition, and no occurrence of a strict solution
in these data. All three families still require exclusion.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- Finite real data, with all selected rows taken on the same four corners.
The weak spectrum conditions retain information useful for local exclusions. -/
structure FiniteSystem (K : Box 8) (b : ℝ[X]) (k : PhaseChart) (p q : ℕ) where
  residual : Residual K k p q
  full : ∀ j, K.lower j < K.upper j
  bands : BandCertificate K
  degree : b.natDegree + k.dropTop = 8
  constant : 0 < b.coeff 0
  seventh : 0 < b.coeff 7
  spectra : ∀ e o : Bool, Ray 8 (View.spectrum K b false e o)
  rows : AlternatingRows K b k p q

namespace FiniteSystem

variable {K : Box 8} {b : ℝ[X]} {k : PhaseChart} {p q : ℕ}

/-- All four corner polynomials inherit exactly the physical nonnegativity. -/
def of_witness (W : Witness K) (hw : ∀ j, K.lower j < K.upper j)
    (hr : Residual K W.chart W.left W.right) :
    FiniteSystem K W.poly W.chart W.left W.right where
  residual := hr
  full := hw
  bands := BandCertificate.of_stable W.stable
  degree := W.degree
  constant := by
    have h := W.positive_at_start false W.offset_zero
    simpa [View.ev,← coeff_zero_eq_eval_zero,coeff_evenAxis] using h
  seventh := (weakReference_coeff_seven_one_pos W.stable W.failed W.cert).1
  spectra e o := by
    have hd := W.spectrum_degree false e o
    apply Ray.of_nonneg (Nat.le_of_add_right_le hd)
    intro t ht
    rcases ht.eq_or_lt with h | h
    · subst t
      exact (W.spectrum_zero false e o W.offset_zero).le
    · exact W.spectrum_nonneg false e o t h
  rows := W.alternating

variable (S : FiniteSystem K b k p q)

include S

/-- Sufficiency of the alternating readings, including a selected infinity. -/
theorem failed : ¬ K.HasSPR := by
  have hd := S.degree
  have hd' : b.natDegree ≤ 8 := Nat.le_of_add_right_le hd.le
  rcases S.residual with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
  · exact S.rows.regular S.bands.stable hd' (Or.inr h)
  · subst k
    change b.natDegree + 1 = 8 at hd
    exact S.rows.infinity S.bands.stable hd' (coeff_eq_zero_of_natDegree_lt (by omega)) S.seventh
  · exact S.rows.regular S.bands.stable hd' (Or.inl h)

/-- The finite spectral identities imply nonnegativity for every original
denominator and every real frequency, including zero and negative frequencies. -/
theorem weak (a : ℝ[X]) (ha : K.Contains a) (w : ℝ) : 0 ≤ ratioRe a b w := by
  let x := w^2
  let U := (evenAxis b).eval x
  let V := (oddAxis b).eval x
  let e := decide (U < 0)
  let o := decide (V < 0)
  have hx : 0 ≤ x := sq_nonneg _
  obtain ⟨h₁,h₂,h₃,h₄⟩ := parityEnd_bounds ha hx
  have hh := (S.spectra e o).nonneg x hx
  have heq (i j : Bool) : View.spectrum K b false i j =
      evenAxis b * evenEnd K i + X * oddAxis b * oddEnd K j := by cases j <;> rfl
  rw [heq,eval_add,eval_mul,eval_mul,eval_mul,eval_X] at hh
  have hE : U * (evenEnd K e).eval x ≤ U * (evenAxis a).eval x := by
    by_cases he : U < 0
    · simpa [e,he] using mul_le_mul_of_nonpos_left h₂ he.le
    · simpa [e,he] using mul_le_mul_of_nonneg_left h₁ (not_lt.mp he)
  have hO : x * V * (oddEnd K o).eval x ≤ x * V * (oddAxis a).eval x := by
    by_cases ho : V < 0
    · simpa [o,ho] using mul_le_mul_of_nonpos_left h₄ (mul_nonpos_of_nonneg_of_nonpos hx ho.le)
    · simpa [o,ho] using mul_le_mul_of_nonneg_left h₃ (mul_nonneg hx (not_lt.mp ho))
  change 0 ≤ (Segment.value b (Complex.I * w) / Segment.value a (Complex.I * w)).re
  rw [Segment.real_ratio,pairing_axes]
  exact div_nonneg (hh.trans (add_le_add hE hO)) (Complex.normSq_nonneg _)

end FiniteSystem

/-- Extract a finite system even if the original counterexample had degenerate sides. -/
theorem exists_finite_system (h : ¬ P 8) :
    ∃ K b k p q, Nonempty (FiniteSystem K b k p q) := by
  obtain ⟨K,hw,W,hr⟩ := residual_witness h
  exact ⟨_,_,_,_,_,⟨FiniteSystem.of_witness W hw hr⟩⟩

end
end SPR.N8
