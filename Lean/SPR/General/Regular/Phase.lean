import SPR.General.Regular.Edges
import SPR.General.Loss.Cells

/-!
# Phase cells for actual positive-leading sources

Normalization is used only to evaluate an angle for one source.
The contact identity scales by its positive leading coefficient.
Cells select the physical extreme coefficients of the original box.
-/

namespace SPR.General.Regular

open Polynomial WideBoxes RadiusBound
open Loss (InPhaseCell phaseCell quadrantEvenNegative quadrantOddNegative)

variable {n : ℕ} {K : RawBox n} {a b h : ℝ[X]} {w l : ℝ}

noncomputable section

local notation "quarter" => (Real.pi / 2)

/-- Positive scalar multiplication leaves the root phase unchanged. -/
theorem phase_scale {r : ℝ} (hr : 0 < r) (a : ℝ[X]) :
    rootPhase (C r * a) = rootPhase a := by
  have hn : algebraMap ℝ ℂ r ≠ 0 := by rw [Complex.coe_algebraMap]; exact_mod_cast hr.ne'
  have he : complexRoots (C r * a) = complexRoots a := by
    rw [complexRoots, complexRoots, Polynomial.map_mul, map_C, roots_C_mul _ hn]
  funext x
  classical
  exact congrArg (fun m : Multiset ℂ ↦
    ∑ z : m, Real.arctan ((x - (z : ℂ).im) / (-(z : ℂ).re))) he

theorem Contact.gap (R : Contact K b a w l) (H : Full K b h) (hm : b.Monic) :
    rootPhase a w - rootPhase b w = if 0 < l then quarter else -quarter := by
  let B : Loss.ReferencePhase b := ⟨b, 1, false, hm, H.hurwitz, one_pos,
    by simp [(H.positive (Nat.zero_le _)).ne'], by simp⟩
  obtain ⟨p, hp, r, hr, he⟩ := K.projective_of_contains R.mem
  have hw (x : ℝ) : 0 ≤ ratioRe p b x := by
    have hi := H.toWeak.ratio R.mem x
    rw [he] at hi
    simp only [ratioRe, eval₂_mul, eval₂_C, Complex.coe_algebraMap, mul_comm (r : ℂ),
      div_mul_eq_div_div, Complex.div_ofReal_re] at hi
    simpa only [zero_mul] using! (le_div_iff₀ hr).mp hi
  have hv : Segment.value p (axis w) = axis w * ((l/r : ℝ) : ℂ) * Segment.value b (axis w) := by
    have hh := Loss.value_of_physical_height R.even R.odd
    rw [he] at hh
    have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [Segment.value, eval₂_mul, eval₂_C, Complex.coe_algebraMap] at hh ⊢
    push_cast
    field_simp
    linear_combination hh
  have hg := B.contact_gap hp.1 (K.stable_iff_projective.mp H.stable _ hp) hw R.pos hv
  rw [he, phase_scale hr]
  simpa only [B, Loss.ReferencePhase.angle, Bool.false_eq_true, if_false, add_zero,
    zero_add, div_pos_iff_of_pos_right hr] using hg

theorem Contact.cell (R : Contact K b a w l) (H : Full K b h) (hm : b.Monic) :
    InPhaseCell (phaseCell (rootPhase b w)) (rootPhase b w) := by
  have hn := H.order
  obtain ⟨he, ho⟩ := H.toWeak.axes R.mem R.pos R.zero
  obtain ⟨hE, hO⟩ := Loss.axis_values_of_phase R.pos (value_phase H.hurwitz hm w)
  rw [hE] at he
  rw [hO] at ho
  exact Loss.phaseCell_spec (Loss.phase_pos H.hurwitz
    (by rw [H.exact_degree]; omega) R.pos).le (right_ne_zero_of_mul he)
      (right_ne_zero_of_mul ho)

theorem Contact.selected (R : Contact K b a w l) (H : Full K b h) (hm : b.Monic) :
    a = vertex K (quadrantEvenNegative (phaseCell (rootPhase b w)))
      (quadrantOddNegative (phaseCell (rootPhase b w))) := by
  have off {u v : ℝ} (hu : 0 < u) : decide (u * v < 0) = decide (v < 0) := by
    have heq : u * v < 0 ↔ v < 0 :=
      ⟨fun h ↦ neg_of_mul_neg_right h hu.le, mul_neg_of_pos_of_neg hu⟩
    simp only [heq]
  obtain ⟨he, ho⟩ := Loss.axis_values_of_phase R.pos (value_phase H.hurwitz hm w)
  obtain ⟨hc, hs⟩ := (R.cell H hm).trig_signs
  have hp := rootAmplitude_pos H.hurwitz w
  rw [R.vertex_eq H.toWeak, he, ho, off hp, off (div_pos hp R.pos), hc, hs]

/-- Ordered actual contacts and a single monic weak reference. -/
structure Diagram (n : ℕ) where
  K : RawBox n
  ref : ℝ[X]
  high : ℝ[X]
  monic : ref.Monic
  data : Full K ref high
  rows : Chain K ref

namespace Diagram

variable (D : Diagram n)

theorem down (i : Fin (n + 1)) (hi : (n - i.val) % 2 = 1) : D.rows.height i < 0 := by
  simpa only [(Nat.odd_iff.mpr hi).neg_one_pow, neg_one_mul, neg_pos] using D.rows.sign i

theorem up (i : Fin (n + 1)) (hi : (n - i.val) % 2 = 0) : 0 < D.rows.height i := by
  simpa only [(Nat.even_iff.mpr hi).neg_one_pow, one_mul] using D.rows.sign i

/-- Reference and source cell numbers, with phase measured in quadrants. -/
def cell (i : Fin (n + 1)) := phaseCell (rootPhase D.ref (D.rows.freq i))

def actual (i : Fin (n + 1)) :=
  if 0 < D.rows.height i then D.cell i + 1 else D.cell i - 1

def t (i : Fin (n + 1)) := D.rows.freq i ^ 2

theorem pos (i : Fin (n + 1)) : 0 < D.t i := sq_pos_of_pos (D.rows.contact i).pos

theorem increasing : StrictMono D.t :=
  fun i _ hij ↦ pow_lt_pow_left₀ (D.rows.ordered hij) (D.rows.contact i).pos.le (by decide)

theorem selected (i : Fin (n + 1)) :
    D.rows.source i = vertex D.K (quadrantEvenNegative (D.cell i))
      (quadrantOddNegative (D.cell i)) :=
  (D.rows.contact i).selected D.data D.monic

theorem inside (i : Fin (n + 1)) :
    InPhaseCell (D.cell i) (rootPhase D.ref (D.rows.freq i)) :=
  (D.rows.contact i).cell D.data D.monic

theorem signs (i : Fin (n + 1)) :
    decide ((evenAxis D.ref).eval (D.t i) < 0) = quadrantEvenNegative (D.cell i) ∧
    decide ((oddAxis D.ref).eval (D.t i) < 0) = quadrantOddNegative (D.cell i) := by
  have hp := (D.rows.contact i).pos
  have hu := rootAmplitude_pos D.data.hurwitz (D.rows.freq i)
  obtain ⟨he, ho⟩ := Loss.axis_values_of_phase hp
    (value_phase D.data.hurwitz D.monic (D.rows.freq i))
  have sg {x y : ℝ} (hx : 0 < x) : x * y < 0 ↔ y < 0 :=
    ⟨fun h ↦ neg_of_mul_neg_right h hx.le, mul_neg_of_pos_of_neg hx⟩
  simp only [t, he, ho, sg hu, sg (div_pos hu hp)]
  exact (D.inside i).trig_signs

theorem off (i : Fin (n + 1)) :
    (evenAxis D.ref).eval (D.t i) ≠ 0 ∧ (oddAxis D.ref).eval (D.t i) ≠ 0 :=
  D.data.toWeak.axes (D.rows.contact i).mem (D.rows.contact i).pos (D.rows.contact i).zero

theorem lower (i : Fin (n + 1)) (hi : D.rows.height i < 0) : 1 ≤ D.cell i := by
  have hn := D.data.order
  have R := D.rows.contact i
  have hp := Loss.phase_pos (D.data.stable _ R.mem) (by rw [R.mem.1]; omega) R.pos
  have he := R.gap D.data D.monic
  rw [if_neg hi.not_gt] at he
  apply (D.inside i).index_le
  rw [Nat.cast_one, one_mul]
  linarith only [he, hp]

theorem source_inside (i : Fin (n + 1)) :
    InPhaseCell (D.actual i) (rootPhase (D.rows.source i) (D.rows.freq i)) := by
  have R := D.rows.contact i
  have he := R.gap D.data D.monic
  have hr := D.inside i
  unfold actual
  by_cases hs : 0 < D.rows.height i
  · rw [if_pos hs] at he ⊢
    rw [sub_eq_iff_eq_add.mp he, add_comm quarter]
    exact hr.add_quarter
  · rw [if_neg hs] at he ⊢
    have hl := D.lower i (lt_of_le_of_ne (le_of_not_gt hs) R.height)
    unfold InPhaseCell at hr ⊢
    rw [Nat.cast_sub hl, Nat.cast_one]
    constructor <;> linarith only [hr.1, hr.2, he]

theorem upper (i : Fin (n + 1)) (hi : 0 < D.rows.height i) : D.cell i + 1 < n := by
  have hn := D.data.order
  have ha := (D.rows.contact i).mem
  have hd : 0 < (D.rows.source i).natDegree := by rw [ha.1]; omega
  have h := (D.source_inside i).index_lt
    (Loss.phase_lt_limit (D.data.stable _ ha) hd (D.rows.freq i)).le
  rwa [actual, if_pos hi, ha.1] at h

theorem mono : Monotone D.cell := by
  have hn := D.data.order
  intro i j hij
  exact (D.inside i).index_mono (D.inside j)
    ((rootPhase_strictMono D.data.hurwitz (by rw [D.data.exact_degree]; omega)).monotone
      (D.rows.ordered.monotone hij))

theorem switch {i j : Fin (n + 1)} (hij : i < j) (hi : 0 < D.rows.height i)
    (hj : D.rows.height j < 0) : D.cell i < D.cell j := by
  refine lt_of_le_of_ne (D.mono hij.le) fun he ↦ ?_
  have hn := D.data.order
  have heq : D.rows.source i = D.rows.source j := by rw [D.selected i, he, ← D.selected j]
  have hr := D.source_inside i
  rw [heq] at hr
  have ha := (D.rows.contact j).mem
  have hd : 0 < (D.rows.source j).natDegree := by rw [ha.1]; omega
  have h := hr.index_mono (D.source_inside j)
    (rootPhase_strictMono (D.data.stable _ ha) hd (D.rows.ordered hij)).le
  rw [actual, actual, if_pos hi, if_neg hj.not_gt, he] at h
  omega

end Diagram

/-- A failure produces an alternating phase diagram of the same order. -/
theorem diagram_of_failure (hn : 3 ≤ n) (hs : K.Stable) (hf : ¬ K.Solved)
    (hp : P (n + 1)) : Nonempty (Diagram n) := by
  obtain ⟨t, _, c, h, hm, hc, ⟨A⟩⟩ := chain_of_failure hn hs hf hp
  exact ⟨K.cut t, c, h, hm, hc, A⟩

end

end SPR.General.Regular
