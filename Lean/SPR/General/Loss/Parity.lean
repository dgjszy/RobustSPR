import SPR.General.ContactRows
import SPR.General.RadiusBound.AxisWronskian

/-!
# A fixed parity suffices at every positive order

For a stable ordinary box, use the common parity block as a weak direction.
At its finite positive contacts, the other block of one fixed member has
the correct sign for every member, by the common derivative of the fixed
axis. The same member pays for either compact endpoint. This argument also
handles a box with all coefficient intervals degenerate.
-/

namespace SPR.General.Loss

open Polynomial Set RadiusBound

noncomputable section

theorem even_assemble (F G : ℝ[X]) : evenAxis (assemble F G) = F := by
  ext j
  rw [coeff_evenAxis, coeff_assemble_even, ← mul_assoc, ← mul_pow]
  norm_num

theorem odd_assemble (F G : ℝ[X]) : oddAxis (assemble F G) = G := by
  ext j
  rw [coeff_oddAxis, coeff_assemble_odd, ← mul_assoc, ← mul_pow]
  norm_num

theorem degree_assemble {n : ℕ} (hn : 1 ≤ n) {F G : ℝ[X]}
    (he : F.natDegree ≤ n / 2) (ho : G.natDegree ≤ (n - 1) / 2) :
    (assemble F G).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [show j = 2 * (j/2) by omega, coeff_assemble_even,
      coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j/2), mul_zero]
  · rw [show j = 2 * (j/2) + 1 by omega, coeff_assemble_odd,
      coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j/2), mul_zero]

/-- The parity projection of an actual polynomial, including its endpoints. -/
def part (p : ℝ[X]) (even : Bool) : ℝ[X] :=
  if even then assemble (evenAxis p) 0 else assemble 0 (oddAxis p)

theorem part_coeff (p : ℝ[X]) (even : Bool) (j : ℕ) :
    (part p even).coeff j = if j % 2 = (if even then 0 else 1) then p.coeff j else 0 := by
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j/2,by omega⟩
    cases even <;> simp [part, hj, coeff_assemble_even, coeff_evenAxis, ← mul_assoc, ← mul_pow]
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k + 1 := ⟨j/2,by omega⟩
    cases even <;> simp [part, hj, coeff_assemble_odd, coeff_oddAxis, ← mul_assoc, ← mul_pow]

theorem degree_part (p : ℝ[X]) (e : Bool) : (part p e).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [part_coeff, coeff_eq_zero_of_natDegree_lt hj, ite_self]

private theorem signed_product {a b d : ℝ} (h : 0 < a / d * (b / d)) : 0 < a*b := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at h
  rw [div_mul_div_comm] at h
  exact (div_pos_iff_of_pos_right (mul_self_pos.mpr hd)).mp h

theorem pairing_part {a c : ℝ[X]} (ha : IsHurwitz a) (hc : IsHurwitz c)
    (ha₁ : 1 ≤ a.natDegree) (hc₁ : 1 ≤ c.natDegree)
    (e : Bool) (he : if e then evenAxis a = evenAxis c else oddAxis a = oddAxis c)
    {w : ℝ} (hw : 0 < w ^ 2) :
    0 ≤ Segment.pairing a (part c e) w ∧
      (Segment.pairing a (part c e) w = 0 → 0 < Segment.pairing a c w) := by
  rw [pairing_axes, pairing_axes]
  cases e
  · simp only [Bool.false_eq_true, ↓reduceIte] at he
    simp only [part, Bool.false_eq_true, ↓reduceIte, even_assemble,odd_assemble,
      eval_zero,zero_mul,zero_add,he]
    refine ⟨by rw [mul_assoc]; exact mul_nonneg hw.le (mul_self_nonneg _), fun hz ↦ ?_⟩
    have hroot : (oddAxis c).eval (w^2) = 0 := by
      rw [mul_assoc, mul_eq_zero, mul_self_eq_zero] at hz
      exact hz.resolve_left hw.ne'
    have h₁ := residue_even_odd_pos ha ha₁ hw (he.symm ▸ hroot)
    rw [he] at h₁
    rw [hz,add_zero]
    exact signed_product (mul_pos (residue_even_odd_pos hc hc₁ hw hroot) h₁)
  · simp only [↓reduceIte] at he
    simp only [part, ↓reduceIte, even_assemble,odd_assemble,eval_zero,mul_zero,
      zero_mul,add_zero,he]
    refine ⟨mul_self_nonneg _, fun hz ↦ ?_⟩
    have hroot := mul_self_eq_zero.mp hz
    have h₁ := residue_odd_even_neg ha ha₁ hw (he.symm ▸ hroot)
    rw [he] at h₁
    rw [hz,zero_add,mul_assoc]
    exact mul_pos hw (signed_product (mul_pos_of_neg_of_neg
      (residue_odd_even_neg hc hc₁ hw hroot) h₁))


variable {n : ℕ} {K : Box n}

theorem coeff_zero_pos (hs : K.Stable) {a : ℝ[X]} (ha : K.Contains a) :
    0 < a.coeff 0 :=
  Hurwitz.hurwitz_coeff_pos (hs a ha) (by rw [ha.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)

theorem coeff_top {a : ℝ[X]} (ha : K.Contains a) : a.coeff n = 1 :=
  (congrArg a.coeff ha.2.1.symm).trans ha.1.leadingCoeff

theorem physical_point {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ w : ℝ, 0 < w ^ 2 ∧ w ^ 2 / (1 + w ^ 2) = x := by
  obtain ⟨w, hw⟩ := finite_compactification_surj hx.1.le hx.2
  have hw₀ : w ≠ 0 := by
    intro h
    subst w
    simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div] at hw
    exact hx.1.ne hw
  exact ⟨w,sq_pos_of_ne_zero hw₀,hw⟩

private theorem part_nonneg {a : ℝ[X]} {j : ℕ} (ha : 0 ≤ a.coeff j) (e : Bool) :
    0 ≤ (part a e).coeff j := by
  rw [part_coeff]
  split_ifs <;> first | exact ha | exact le_rfl

/-- A single member supplies the strict direction at every contact of the
common parity, including the zero and infinite compact endpoints. -/
theorem hasSPR_of_fixed_axis (hn : 1 ≤ n) (hs : K.Stable) {c : ℝ[X]}
    (hc : K.Contains c) (e : Bool) (hfix : ∀ a, K.Contains a →
      if e then evenAxis a = evenAxis c else oddAxis a = oddAxis c) :
    K.HasSPR := by
  let v : RowSpace n := fun j ↦ (part c e).coeff j
  let d : RowSpace n := fun j ↦ c.coeff j
  have hv : numeratorPoly v = part c e :=
    numeratorPoly_eq_of_degree ((degree_part ..).trans hc.2.1.le)
  have hd : numeratorPoly d = c := numeratorPoly_eq_of_degree hc.2.1.le
  have hrow (r : RowSpace n) (hr : r ∈ K.compactRows) :
      0 ≤ rowDot r v ∧ (rowDot r v = 0 → 0 < rowDot r d) := by
    obtain ⟨⟨q,x⟩,⟨hq,hx⟩,rfl⟩ := hr
    change x ∈ Icc (0 : ℝ) 1 at hx
    let a := monicPoly q
    have ha : K.Contains a := K.contains_monicPoly q (Box.mem_coefficients_iff.mp hq)
    change 0 ≤ rowDot (compactRow a x) v ∧
      (rowDot (compactRow a x) v = 0 → 0 < rowDot (compactRow a x) d)
    rcases eq_or_lt_of_le hx.1 with hx₀ | hx₀
    · rw [← hx₀,rowDot_compactRow_zero,rowDot_compactRow_zero]
      exact ⟨mul_nonneg (part_nonneg (coeff_zero_pos hs hc).le e)
        (coeff_zero_pos hs ha).le,fun _ ↦ mul_pos (coeff_zero_pos hs hc) (coeff_zero_pos hs ha)⟩
    rcases lt_or_eq_of_le hx.2 with hx₁ | hx₁
    · obtain ⟨w,hw,rfl⟩ := physical_point ⟨hx₀,hx₁⟩
      have h := pairing_part (hs a ha) (hs c hc)
        (hn.trans_eq ha.2.1.symm) (hn.trans_eq hc.2.1.symm) e (hfix a ha) hw
      have hp : 0 < (1+w^2)^n := by positivity
      rw [rowDot_at_frequency ha.2.1.le,rowDot_at_frequency ha.2.1.le,hv,hd]
      exact ⟨div_nonneg h.1 hp.le, fun hz ↦
        div_pos (h.2 ((div_eq_zero_iff.mp hz).resolve_right hp.ne')) hp⟩
    · rw [hx₁,rowDot_compactRow_one ha.2.1.le,rowDot_compactRow_one ha.2.1.le,
        coeff_top ha,mul_one,mul_one]
      have hp : 0 < c.coeff n := by rw [coeff_top hc]; exact one_pos
      exact ⟨part_nonneg hp.le e, fun _ ↦ hp⟩
  exact Box.hasSPR_of_contact_direction hs v d (fun r hr ↦ (hrow r hr).1)
    (fun r hr ↦ (hrow r hr).2)

/-- A parity has at least one coefficient with a positive interval length. -/
def Active (K : Box n) (k : ℕ) : Prop :=
  ∃ j : Fin n, (j : ℕ) % 2 = k ∧ K.lower j < K.upper j

theorem fixed_coeff (k : ℕ) (h : ¬Active K k) {a : ℝ[X]} (ha : K.Contains a)
    (j : ℕ) (hj : j % 2 = k) : a.coeff j = (monicPoly K.lower).coeff j := by
  rcases lt_trichotomy j n with hjn | rfl | hjn
  · let i : Fin n := ⟨j,hjn⟩
    have hu : K.upper i ≤ K.lower i := le_of_not_gt (fun hi ↦ h ⟨i,hj,hi⟩)
    exact (((ha.2.2 i).2.trans hu).antisymm (ha.2.2 i).1).trans (coeff_monicPoly _ i).symm
  · have hc := K.contains_monicPoly K.lower (fun i ↦ ⟨le_rfl,K.ordered i⟩)
    rw [coeff_top ha,coeff_top hc]
  · rw [coeff_eq_zero_of_natDegree_lt (ha.2.1.trans_lt hjn),
      coeff_eq_zero_of_natDegree_lt ((monicPoly_degree K.lower).2.trans_lt hjn)]

/-- In every failed stable box of positive order, both parities vary.
No assumption of full width is made. -/
theorem active_of_failure (hn : 1 ≤ n) (hs : K.Stable) (hf : ¬K.HasSPR) :
    Active K 0 ∧ Active K 1 := by
  have hc := K.contains_monicPoly K.lower (fun i ↦ ⟨le_rfl,K.ordered i⟩)
  constructor
  · by_contra h
    apply hf
    apply hasSPR_of_fixed_axis hn hs hc true
    intro a ha
    change evenAxis a = _
    ext j
    rw [coeff_evenAxis,coeff_evenAxis,fixed_coeff 0 h ha _ (by omega)]
  · by_contra h
    apply hf
    apply hasSPR_of_fixed_axis hn hs hc false
    intro a ha
    change oddAxis a = _
    ext j
    rw [coeff_oddAxis,coeff_oddAxis,fixed_coeff 1 h ha _ (by omega)]

end
end SPR.General.Loss

