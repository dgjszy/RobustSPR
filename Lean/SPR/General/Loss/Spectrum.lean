import SPR.General.Loss.Rigidity

/-!
# Contact spectra on the compact interval

A zero in the open interval has multiplicity at least two. A selected
endpoint is a zero for *every* source in the box. This distinction lets
a single product count both kinds of nodes without case splits on the
degree of the weak numerator.
-/

namespace SPR.General.Loss

open Polynomial Set RadiusBound
open scoped Topology

noncomputable section

variable {n : ℕ} {K : Box n} {a b p : ℝ[X]} {x : ℝ}

/-- The physical pairing spectrum in the projective coordinate. -/
def spectrum (n : ℕ) (a b : ℝ[X]) : ℝ[X] :=
  compactScalarPolynomial n (pairingSpectrum n a b)

theorem spectrum_degree (n : ℕ) (a b : ℝ[X]) : (spectrum n a b).natDegree ≤ n :=
  compactScalarPolynomial_degree_le _ _

theorem spectrum_coeff {k : ℕ} (hk : k ≤ n) :
    (pairingSpectrum n a b).coeff k = WideBoxes.pairingCoeff a b k := by
  simp only [pairingSpectrum,finsetSum_coeff,coeff_C_mul_X_pow]
  simp [hk]

theorem spectrum_eval (hb : b.natDegree ≤ n) (a : ℝ[X]) (x : ℝ) :
    (spectrum n a b).eval x =
      rowDot (compactRow (n := n) a x) (fun j ↦ b.coeff j) := by
  rw [spectrum,eval_compactScalarPolynomial,rowDot_compactRow,numeratorPoly_eq_of_degree hb]
  unfold compactScalarEval
  apply Finset.sum_congr rfl
  intro k hk
  rw [spectrum_coeff (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

theorem Reference.spectrum_ne (h : Reference K b) (ha : K.Contains a) :
    spectrum n a b ≠ 0 := by
  intro hz
  exact pairingSpectrum_ne_zero ha.1 ha.2.1 (h.stable a ha) h.degree h.ne
    (compact_zero (pairingSpectrum_degree_le n a b) hz)

theorem Reference.nonnegative (h : Reference K b) (ha : K.Contains a)
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ (spectrum n a b).eval x := by
  rw [spectrum_eval h.degree]
  exact nonnegative_rows h.stable h.degree h.weak _ (K.compactRow_mem ha hx)

theorem interior_square (hp : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ p.eval y)
    (hx : x ∈ Ioo (0 : ℝ) 1) (he : p.eval x = 0) : (X - C x)^2 ∣ p := by
  have hmin : IsLocalMin (fun t ↦ p.eval t) x := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [he]
    exact hp t ⟨ht.1.le,ht.2.le⟩
  have hd : p.derivative.eval x = 0 := hmin.hasDerivAt_eq_zero (p.hasDerivAt x)
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr he
  have hq' : q.eval x = 0 := by simpa [hq,derivative_mul] using hd
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hq'
  exact ⟨r,by rw [hq,hr,pow_two,mul_assoc]⟩

/-- A row has zero pairing with its own reference, including artificial
endpoint insertions. -/
theorem Row.tight (R : Row K b) (h : Reference K b) :
    (spectrum n R.den b).eval R.coord = 0 := by
  rw [spectrum_eval h.degree,R.test,numeratorPoly_eq_of_degree h.degree]
  simp [det, mul_comm (evenAxis b), compactScalarEval]

theorem Row.shared_zero (R : Row K b) (h : Reference K b) (ha : K.Contains a)
    (hx : R.coord = 0 ∨ R.coord = 1) : (spectrum n a b).eval R.coord = 0 := by
  rw [spectrum_eval h.degree]
  rcases hx with hz | hz
  · rw [hz,rowDot_compactRow_zero,Fin.val_zero,(R.origin hz).1,zero_mul]
  · rw [hz,rowDot_compactRow_one ha.2.1.le]
    change b.coeff n * a.coeff n = 0
    rw [(R.infinity hz).1,zero_mul]

end
end SPR.General.Loss

