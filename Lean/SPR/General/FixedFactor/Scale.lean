import SPR.General.FixedFactor.Product

/-!
# The scalar height of a contact survives common multiplication

At a positive frequency the two complex values remain in exactly
the same imaginary ratio. At the two ends the same scalar factor
appears in the affected coefficient of the source and the reference.
-/

namespace SPR.General.FixedFactor

open Polynomial WideBoxes Regular Essential RadiusBound Set

noncomputable section

variable {n : ℕ} {K : RawBox n} {a b g : ℝ[X]} {w l : ℝ}

/-- Real and imaginary parts of a product in the squared-frequency axes. -/
private theorem axes (g a : ℝ[X]) (hw : 0 < w) :
    (evenAxis (g * a)).eval (w^2) = (evenAxis g).eval (w^2) * (evenAxis a).eval (w^2)
      - w^2 * (oddAxis g).eval (w^2) * (oddAxis a).eval (w^2) ∧
    (oddAxis (g * a)).eval (w^2) = (evenAxis g).eval (w^2) * (oddAxis a).eval (w^2)
      + (oddAxis g).eval (w^2) * (evenAxis a).eval (w^2) := by
  have he : Segment.value (g * a) (axis w) = Segment.value g (axis w) * Segment.value a (axis w) :=
    eval₂_mul ..
  constructor
  · have h := congrArg Complex.re he
    simp only [axis, Complex.mul_re, value_evenAxis, value_oddAxis] at h
    rw [h]
    ring
  · apply mul_left_cancel₀ hw.ne'
    have h := congrArg Complex.im he
    simp only [axis, Complex.mul_im, value_evenAxis, value_oddAxis] at h
    rw [h]
    ring

private theorem interior (R : Contact K b a w l) (g : ℝ[X]) :
    (evenAxis (g * a)).eval (w^2) = -(w^2) * (oddAxis (g * b)).eval (w^2) * l ∧
    (oddAxis (g * a)).eval (w^2) = (evenAxis (g * b)).eval (w^2) * l := by
  rw [(axes g a R.pos).1, (axes g a R.pos).2, R.even, R.odd,
    (axes g b R.pos).2, (axes g b R.pos).1]
  constructor <;> ring

private theorem scale (H : Weak K b) (R : Node K b) (h : Contact K b R.den w l)
    (he : w ^ 2 / (1 + w ^ 2) = R.x) : R.l = R.x * l := by
  have hn := H.order
  obtain ⟨f, hd, hf⟩ := Essential.lift H (compactPullback_degree_le (n - 1) (1 : ℝ[X]))
  have hh := (R.eval (vec n f)).symm.trans
    (Loss.height_scalar (by omega) R.mem.1.le H.degree he h.even h.odd _)
  simpa only [from_vec hd, hf, compactScalarEval_pullback (by simp : (1 : ℝ[X]).natDegree ≤
    n - 1) R.unit, eval_one, mul_one] using hh

/-- One and the same signed scalar works before and after multiplication.
The polynomial degree used in compactification changes with the factor. -/
theorem identity (H : Weak K b) (hg : IsHurwitz g) (R : Node K b)
    (v : RowSpace (n + g.natDegree)) :
    rowDot (compactRow (g * R.den) R.x) v =
      R.l * compactScalarEval (n + g.natDegree - 1) (Loss.det (g * b) (numeratorPoly v)) R.x := by
  have hn := H.order
  rcases R.unit.1.eq_or_lt with h | hl
  · have hz := R.zero
    rw [← h, rowDot_compactRow_zero] at hz
    have hb : b.coeff 0 = 0 := (mul_eq_zero.mp hz).resolve_right (K.coeff_pos R.mem 0).ne'
    have hv : (numeratorPoly v).coeff 0 = v 0 := coeff_numeratorPoly v 0
    have h₀ : (numeratorPoly (1 : RowSpace n)).coeff 0 = 1 :=
      coeff_numeratorPoly (1 : RowSpace n) 0
    have hs := R.eval 1
    rw [← h, rowDot_compactRow_zero, compactScalarEval_zero, Loss.det_constant, hb,
      zero_mul, zero_sub, h₀, mul_one, Pi.one_apply, one_mul] at hs
    rw [← h, rowDot_compactRow_zero, compactScalarEval_zero, Loss.det_constant,
      mul_coeff_zero, mul_coeff_zero, mul_coeff_one, hb, hv, hs]
    ring
  rcases R.unit.2.eq_or_lt with h | hu
  · have hz := R.zero
    rw [h, rowDot_compactRow_one R.mem.1.le] at hz
    have hb : b.coeff n = 0 :=
      (mul_eq_zero.mp hz).resolve_right (K.coeff_pos R.mem (Fin.last n)).ne'
    have h₁ : (numeratorPoly (1 : RowSpace n)).coeff n = 1 :=
      coeff_numeratorPoly (1 : RowSpace n) (Fin.last n)
    have hs := R.eval 1
    rw [h, rowDot_compactRow_one R.mem.1.le, compactScalarEval_one,
      Loss.det_top (by omega) H.degree (natDegree_numeratorPoly_le _),
      hb, zero_mul, sub_zero, h₁, mul_one, Pi.one_apply, one_mul] at hs
    have hb' : b.natDegree ≤ n - 1 := by
      have hn' := H.degree
      have hne : b.natDegree ≠ n := fun e ↦ (leadingCoeff_ne_zero.mpr H.ne)
        (by rw [leadingCoeff, e, hb])
      omega
    have hh : (g * b).natDegree < n + g.natDegree :=
      natDegree_mul_le.trans_lt (by omega)
    have hv : (numeratorPoly v).coeff (n + g.natDegree) = v (Fin.last _) :=
      coeff_numeratorPoly v (Fin.last _)
    have he : (g * b).coeff (n + g.natDegree - 1) =
        g.leadingCoeff * b.coeff (n - 1) := by
      rw [show n + g.natDegree - 1 = g.natDegree + (n - 1) by omega,
        coeff_mul_add_eq_of_natDegree_le le_rfl hb', coeff_natDegree]
    have hd : (g * R.den).coeff (n + g.natDegree) = g.leadingCoeff * R.den.coeff n := by
      rw [Nat.add_comm, coeff_mul_add_eq_of_natDegree_le le_rfl R.mem.1.le, coeff_natDegree]
    rw [h, rowDot_compactRow_one (degree R.mem hg).le, compactScalarEval_one,
      Loss.det_top (by omega) (bound H.degree) (natDegree_numeratorPoly_le _),
      coeff_eq_zero_of_natDegree_lt hh, he, hd, hv, hs]
    ring
  · obtain ⟨w, hw, he⟩ := Loss.positive_frequency ⟨hl, hu⟩
    obtain ⟨l, hr⟩ := H.contact R.mem hw (R.physical H he)
    obtain ⟨hE, hO⟩ := interior hr g
    rw [scale H R hr he]
    exact Loss.height_scalar (by omega) (degree R.mem hg).le (bound H.degree) he hE hO v

end

end SPR.General.FixedFactor
