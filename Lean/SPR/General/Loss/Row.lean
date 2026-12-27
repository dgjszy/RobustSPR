import SPR.General.Loss.Reference
import SPR.General.Loss.Determinant
import SPR.General.CompactScalar

/-!
# One scalar evaluation for every physical contact

The multiplier is negative at zero, positive at infinity and has the
physical orientation of the unique active vertex inside the interval.
The row identity holds for every numerator of the given order bound.
-/

namespace SPR.General.Loss

open Polynomial Set RadiusBound

noncomputable section

variable {n : ℕ} {K : Box n} {a b : ℝ[X]} {x : ℝ}

/-- A physical zero of the pairing, expressed as one evaluation of the
contact determinant on the compactified interval. -/
structure Row (K : Box n) (b : ℝ[X]) where
  den : ℝ[X]
  coord : ℝ
  scale : ℝ
  mem : K.Contains den
  axis : coord ∈ Icc 0 1
  nz : scale ≠ 0
  origin : coord = 0 → b.coeff 0 = 0 ∧ scale < 0
  infinity : coord = 1 → b.coeff n = 0 ∧ 0 < scale
  inner : 0 < coord → coord < 1 →
    ∃ w l : ℝ, 0 < w ∧ w ^ 2 / (1 + w ^ 2) = coord ∧ scale = coord * l ∧
      den = contactVertex K b w ∧
      (evenAxis den).eval (w ^ 2) = -(w ^ 2) * (oddAxis b).eval (w ^ 2) * l ∧
      (oddAxis den).eval (w ^ 2) = (evenAxis b).eval (w ^ 2) * l
  test : ∀ f : RowSpace n, rowDot (compactRow den coord) f =
    scale * compactScalarEval (n - 1) (det b (numeratorPoly f)) coord

/-- Insert the physical origin if the weak polynomial vanishes there. -/
def Reference.atZero (h : Reference K b) (ha : K.Contains a) (hb : b.coeff 0 = 0) :
    Row K b where
  den := a
  coord := 0
  scale := -a.coeff 0 / b.coeff 1
  mem := ha
  axis := ⟨le_rfl,zero_le_one⟩
  nz := div_ne_zero (neg_ne_zero.mpr (coeff_zero_pos h.stable ha).ne') h.inner_pos.1.ne'
  origin := fun _ ↦ ⟨hb,div_neg_of_neg_of_pos (neg_neg_of_pos
    (coeff_zero_pos h.stable ha)) h.inner_pos.1⟩
  infinity := by simp
  inner := by simp
  test := by
    intro f
    have h₁ := h.inner_pos.1
    rw [rowDot_compactRow_zero,compactScalarEval_zero,det_constant,hb,zero_mul,zero_sub]
    have he : (numeratorPoly f).coeff 0 = f 0 := coeff_numeratorPoly f 0
    rw [he]
    field_simp

/-- Insert the physical infinite endpoint if the weak polynomial loses its top degree. -/
def Reference.atOne (h : Reference K b) (ha : K.Contains a) (hb : b.coeff n = 0) :
    Row K b where
  den := a
  coord := 1
  scale := 1 / b.coeff (n - 1)
  mem := ha
  axis := ⟨zero_le_one,le_rfl⟩
  nz := (one_div_pos.mpr h.inner_pos.2).ne'
  origin := by simp
  infinity := fun _ ↦ ⟨hb,one_div_pos.mpr h.inner_pos.2⟩
  inner := by simp
  test := by
    intro f
    have h₁ := h.inner_pos.2
    have hn : 1 ≤ n := le_trans (by decide : 1 ≤ 3) h.order
    rw [rowDot_compactRow_one ha.2.1.le,coeff_top ha,mul_one,compactScalarEval_one,
      det_top hn h.degree (natDegree_numeratorPoly_le _),hb,zero_mul,sub_zero]
    have he : (numeratorPoly f).coeff n = f (Fin.last n) := coeff_numeratorPoly f (Fin.last n)
    rw [he]
    field_simp

theorem rowDot_polynomial (ha : K.Contains a) (hb : b.natDegree ≤ n) (w : ℝ) :
    rowDot (compactRow a (w ^ 2 / (1 + w ^ 2))) (fun j : Fin (n+1) ↦ b.coeff j) =
      Segment.pairing a b w / (1 + w ^ 2) ^ n := by
  rw [rowDot_at_frequency ha.2.1.le, numeratorPoly_eq_of_degree hb]

theorem height_scalar (hn : 1 ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n)
    {w l : ℝ} (hx : w ^ 2 / (1 + w ^ 2) = x)
    (he : (evenAxis a).eval (w ^ 2) = -(w ^ 2) * (oddAxis b).eval (w ^ 2) * l)
    (ho : (oddAxis a).eval (w ^ 2) = (evenAxis b).eval (w ^ 2) * l) (f : RowSpace n) :
    rowDot (compactRow a x) f =
      x * l * compactScalarEval (n - 1) (det b (numeratorPoly f)) x := by
  rw [← hx,rowDot_at_frequency ha,pairing_of_contact_height he ho,
    compactScalarEval_at_physical (det_degree hb (natDegree_numeratorPoly_le _)) (sq_nonneg w)]
  have hpow : (1 + w ^ 2) ^ n = (1 + w ^ 2) ^ (n - 1) * (1 + w ^ 2) := by
    rw [← pow_succ,Nat.sub_add_cancel hn]
  unfold det
  rw [hpow]
  field_simp

theorem positive_frequency (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ w : ℝ, 0 < w ∧ w ^ 2 / (1 + w ^ 2) = x := by
  obtain ⟨w,hw,h⟩ := physical_point hx
  exact ⟨|w|,abs_pos.mpr (sq_pos_iff.mp hw),by rwa [sq_abs]⟩

theorem Reference.interior (h : Reference K b) (ha : K.Contains a)
    {w : ℝ} (hw : 0 < w) (hx : x ∈ Ioo (0 : ℝ) 1) (hu : w ^ 2 / (1 + w ^ 2) = x)
    (hz : Segment.pairing a b w = 0) :
    ∃ R : Row K b, R.den = a ∧ R.coord = x := by
  obtain ⟨he,-⟩ := h.axes_ne ha hw.ne' hz
  obtain ⟨l,⟨hl,hl₁,hl₂⟩,-⟩ := existsUnique_contact_height (h.stable _ ha) hz he
  have hn := h.order
  have hi := h.vertex ha hw.ne' hz
  exact ⟨⟨a,x,x*l,ha,⟨hx.1.le,hx.2.le⟩,mul_ne_zero hx.1.ne' hl,
    fun h₀ ↦ (hx.1.ne' h₀).elim, fun h₁ ↦ (hx.2.ne h₁).elim,
    fun _ _ ↦ ⟨w,l,hw,hu,rfl,hi,hl₁,hl₂⟩,
    height_scalar (by omega) ha.2.1.le h.degree hu hl₁ hl₂⟩,rfl,rfl⟩

theorem Reference.row (h : Reference K b) (ha : K.Contains a) (hx : x ∈ Icc (0 : ℝ) 1)
    (hz : rowDot (compactRow a x) (fun j : Fin (n+1) ↦ b.coeff j) = 0) :
    ∃ R : Row K b, R.den = a ∧ R.coord = x := by
  rcases eq_or_lt_of_le hx.1 with h₀ | h₀
  · subst x
    rw [rowDot_compactRow_zero] at hz
    have hb : b.coeff 0 = 0 := (mul_eq_zero.mp hz).resolve_right (coeff_zero_pos h.stable ha).ne'
    exact ⟨h.atZero ha hb,rfl,rfl⟩
  rcases lt_or_eq_of_le hx.2 with h₁ | h₁
  · obtain ⟨w,hw,hu⟩ := positive_frequency ⟨h₀,h₁⟩
    rw [← hu,rowDot_polynomial ha h.degree] at hz
    exact h.interior ha hw ⟨h₀,h₁⟩ hu ((div_eq_zero_iff.mp hz).resolve_right (by positivity))
  · subst x
    rw [rowDot_compactRow_one ha.2.1.le,coeff_top ha,mul_one] at hz
    exact ⟨h.atOne ha hz,rfl,rfl⟩

end
end SPR.General.Loss

