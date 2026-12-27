import SPR.General.Essential.Interpolate

/-!
# No contact can be omitted at a tangency

A quadratic shift can both vanish at the putative missing node and
satisfy one scalar tangency condition. Dividing out the common linear
factor then turns a zero moment into an integral of a square.
-/

namespace SPR.General.Essential

open Polynomial WideBoxes Regular Set RadiusBound

noncomputable section

variable {n : ℕ} {K : RawBox n} {b : ℝ[X]}

theorem dot_add (r v u : RowSpace n) :
    rowDot r (v + u) = rowDot r v + rowDot r u := by
  simp [rowDot, mul_add, Finset.sum_add_distrib]

theorem dot_smul (r v : RowSpace n) (t : ℝ) :
    rowDot r (t • v) = t * rowDot r v := by
  simp [rowDot, mul_left_comm _ t, Finset.mul_sum]

theorem dot_flip {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (u v : RowSpace n) :
    rowDot (compactRow (numeratorPoly u) x) v = rowDot (compactRow (numeratorPoly v) x) u := by
  rcases hx.2.eq_or_lt with rfl | hu
  · have ht (w : RowSpace n) : (numeratorPoly w).coeff n = w (Fin.last n) :=
      coeff_numeratorPoly w (Fin.last n)
    rw [rowDot_compactRow_one (natDegree_numeratorPoly_le _),
      rowDot_compactRow_one (natDegree_numeratorPoly_le _), ht, ht, mul_comm]
  obtain ⟨w, rfl⟩ := finite_compactification_surj hx.1 hu
  rw [rowDot_at_frequency (natDegree_numeratorPoly_le _),
    rowDot_at_frequency (natDegree_numeratorPoly_le _), pairing_axes, pairing_axes]
  ring

theorem pay_linear (hb : b.natDegree ≤ n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (u v : RowSpace n) (t : ℝ) :
    pay b (u + t • v) x = pay b u x + t * pay b v x := by
  simp only [pay, dot_flip hx _ (vec n b), from_vec hb, dot_add, dot_smul]

private theorem quadratic (hn : 4 ≤ n) (H : Weak K b) (N : RowSpace n →ₗ[ℝ] ℝ) (z : ℝ) :
    ∃ d, N d = 0 ∧ ∃ q : ℝ[X], q ≠ 0 ∧ q.natDegree ≤ 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, pay b d x = (x - z) * (x * (1 - x) * q.eval x) := by
  obtain ⟨u, hu⟩ := shift H (P := X - C z) (by rw [natDegree_X_sub_C]; omega)
  by_cases h : N u = 0
  · refine ⟨u, h, 1, one_ne_zero, by simp, fun x hx ↦ ?_⟩
    rw [hu x hx, eval_sub, eval_X, eval_C, eval_one]
    ring
  obtain ⟨v, hv⟩ := shift H (P := (X - C z) * X) (by
    apply natDegree_mul_le.trans
    rw [natDegree_X_sub_C, natDegree_X]
    omega)
  let t := N v / N u
  refine ⟨v + (-t) • u, ?_, X - C t, X_sub_C_ne_zero _, (natDegree_X_sub_C _).le,
    fun x hx ↦ ?_⟩
  · rw [map_add, map_smul, smul_eq_mul, neg_mul, show t * N u = N v from div_mul_cancel₀ _ h]
    ring
  · rw [pay_linear H.degree hx, hu x hx, hv x hx]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    ring

namespace Balance

variable (D : Balance K b)

private theorem square (H : Weak K b) {q P : ℝ[X]} (hq : q ≠ 0) (hd : q.natDegree ≤ 1)
    (hp : P.natDegree ≤ n - 2)
    (he : ∀ i, (D.node i).l * P.eval (D.node i).x =
      (D.node i).x * (1 - (D.node i).x) * q.eval (D.node i).x) : False := by
  have hn := H.order
  have hm := D.moment H (P := P * q) (natDegree_mul_le.trans (by omega))
  simp_rw [eval_mul, ← mul_assoc (D.node _).l, he, mul_assoc _ (q.eval _), ← sq] at hm
  have nh (i) : 0 ≤ (D.node i).x * (1 - (D.node i).x) :=
    mul_nonneg (D.node i).unit.1 (sub_nonneg.mpr (D.node i).unit.2)
  have h0 : X * (X - 1) * q = 0 := by
    apply D.vanish H
    · apply natDegree_mul_le.trans
      have h1 : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
      have h2 := natDegree_mul_le (p := X) (q := (X - 1 : ℝ[X]))
      rw [h1, natDegree_X] at h2
      omega
    intro i
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (D.pos j).le (mul_nonneg (nh j) (sq_nonneg _)))).mp hm
      i (Finset.mem_univ _)
    have hh := (mul_eq_zero.mp hz).resolve_left (D.pos i).ne'
    simp only [eval_mul, eval_sub, eval_X, eval_one]
    rcases mul_eq_zero.mp hh with ht | ht
    · rw [show (D.node i).x * ((D.node i).x - 1) = 0 by linarith, zero_mul]
    · rw [sq_eq_zero_iff.mp ht, mul_zero]
  exact mul_ne_zero (mul_ne_zero X_ne_zero (by simpa using X_sub_C_ne_zero (1 : ℝ))) hq h0

/-- At a boundary admitting a tangent hyperplane, every positive dependence
uses every contact frequency, without any simplicity or endpoint hypothesis. -/
theorem covers (hn : 4 ≤ n) (H : Weak K b) {N : RowSpace n →ₗ[ℝ] ℝ}
    (ht : Tangent K b N) (Z : Node K b) : Z.x ∈ D.support := by
  by_contra hz
  obtain ⟨d, hd, q, hq, hdeg, h⟩ := quadratic hn H N Z.x
  obtain ⟨v, hv, he⟩ := D.interpolate ht hd Z
  let p := compactScalarPolynomial (n - 1) (Loss.det b (numeratorPoly v))
  have ep (R : Node K b) : rowDot R.row v = R.l * p.eval R.x := by
    unfold p
    rw [Node.row, R.eval, eval_compactScalarPolynomial]
  have hp : p.IsRoot Z.x := by
    rw [ep, h _ Z.unit, sub_self, zero_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left Z.ne
  obtain ⟨P, hP⟩ := dvd_iff_isRoot.mpr hp
  have hpd : P.natDegree ≤ n - 2 := by
    by_cases h₀ : P = 0
    · simp [h₀]
    have hh : p.natDegree ≤ n - 1 := compactScalarPolynomial_degree_le _ _
    rw [hP, natDegree_mul (X_sub_C_ne_zero _) h₀, natDegree_X_sub_C] at hh
    omega
  exact D.square H hq hdeg hpd (by
    intro i
    have hl := he i
    rw [ep, hP, eval_mul, eval_sub, eval_X, eval_C, mul_left_comm, h _ (D.node i).unit] at hl
    have hn' : (D.node i).x ≠ Z.x := fun e ↦ hz (e ▸ D.mem i)
    exact mul_left_cancel₀ (sub_ne_zero.mpr hn') hl)

end Balance
end

end SPR.General.Essential
