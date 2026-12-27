import SPR.N8.Obstruction.Omitted
import SPR.N8.Rigidity.Weak

/-!
# Strictification using strictness at prescribed vertices

The weak inequalities hold on the original box. A corner strictly positive
at all positive frequencies removes that corner from every selected grid.
The only remaining case forces a specific upper even spectrum to be an
exact positive multiple of four distinct positive contact squares.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} {f : ℝ[X]}

/-- Positivity at a single actual vertex on the open positive-frequency ray. -/
def StrictCorner (K : Box 8) (f : ℝ[X]) (e o : Bool) : Prop :=
  ∀ w : ℝ, 0 < w → 0 < ratioRe (parityCorner K e o) f w

/-- A prescribed actual spectrum has four distinct positive double roots
and no degree left over. -/
def FourSquares (K : Box 8) (f : ℝ[X]) (e o : Bool) : Prop :=
  ∃ (a : ℝ) (s : Finset ℝ), 0 < a ∧ s.card = 4 ∧ (∀ t ∈ s, 0 < t) ∧
    View.spectrum K f false e o = C a * ∏ t ∈ s, (X - C t)^2

private theorem scale_spectrum (K : Box 8) (f : ℝ[X]) (c : ℝ) (e o : Bool) :
    View.spectrum K (f * C c) false e o = View.spectrum K f false e o * C c := by
  have he : evenAxis (f * C c) = evenAxis f * C c := by
    ext j
    rw [coeff_evenAxis,coeff_mul_C,coeff_mul_C,coeff_evenAxis,mul_assoc]
  have ho : oddAxis (f * C c) = oddAxis f * C c := by
    ext j
    rw [coeff_oddAxis,coeff_mul_C,coeff_mul_C,coeff_oddAxis,mul_assoc]
  simp only [View.spectrum,View.ev,View.od,he,ho,↓reduceIte,Bool.false_eq_true]
  ring

private theorem no_hits (W : Witness K) (hn : f ≠ 0) (hd : f.natDegree ≤ 8)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w)
    {e o : Bool} (h : StrictCorner K f e o) :
    (W.chart.hits W.left W.right e o).card = 0 := by
  obtain ⟨c,hc,he⟩ := weak_ray W.stable W.failed W.cert hn hd hw
  apply W.has_no_hit
  intro t ht
  have hp := h _ (Real.sqrt_pos_of_pos ht)
  let a := parityCorner K e o
  change 0 < (Segment.value f (Complex.I * Real.sqrt t) /
    Segment.value a (Complex.I * Real.sqrt t)).re at hp
  rw [Segment.real_ratio] at hp
  have hv : 0 < Segment.pairing a f (Real.sqrt t) :=
    lt_of_not_ge fun hle ↦ hp.not_ge
      (div_nonpos_of_nonpos_of_nonneg hle (Complex.normSq_nonneg _))
  have hs := View.spectrum_physical K hd false e o ht
  rw [show View.swap false o = o by cases o <;> rfl,if_neg (by decide : false ≠ true),
    one_mul,show View.coord false t = t from rfl] at hs
  have hz := hs.trans_gt hv
  rw [he,scale_spectrum,eval_mul,eval_C] at hz
  exact pos_of_mul_pos_left hz hc.le

/-- A missing vertex forces both the exact top degree and a prescribed
square at a different corner of the very same original box. -/
theorem forced_square (hs : K.Stable) (hf : ¬ K.HasSPR)
    (hn : f ≠ 0) (hd : f.natDegree ≤ 8) (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w)
    {e o : Bool} (h : StrictCorner K f e o) :
    f.natDegree = 8 ∧ FourSquares K f true (e != o) := by
  classical
  obtain ⟨W,_⟩ := witness_of_weak hs hf hn hd hw
  obtain ⟨hd',h₄,_⟩ := W.omitted e o (no_hits W hn hd hw h)
  obtain ⟨a,ha,he⟩ := W.four_square true (e != o) h₄
  obtain ⟨c,hc,hf'⟩ := weak_ray hs hf W.cert hn hd hw
  change f = W.poly * C c at hf'
  let s := W.chart.hits W.left W.right true (e != o)
  constructor
  · rw [hf',natDegree_mul_C hc.ne']
    have hh := W.degree
    rwa [hd',add_zero] at hh
  refine ⟨a*c,s.image W.alternating.x,mul_pos ha hc,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ W.alternating.ordered.injective]
    exact h₄
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact W.alternating.pos _
  · rw [hf',scale_spectrum,he,Finset.prod_image W.alternating.ordered.injective.injOn,
      map_mul,contactSquares]
    unfold s
    ring

/-- Two missing distinct corners are impossible in the chart of a failed box. -/
theorem hasSPR_of_two_strict_corners (hs : K.Stable) (hn : f ≠ 0) (hd : f.natDegree ≤ 8)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a f w)
    {e o i j : Bool} (h : StrictCorner K f e o) (g : StrictCorner K f i j)
    (hne : (i,j) ≠ (e,o)) : K.HasSPR := by
  by_contra hf
  obtain ⟨W,_⟩ := witness_of_weak hs hf hn hd hw
  have hp := ((W.omitted e o (no_hits W hn hd hw h)).2.2 i j).resolve_left hne
  exact hp.ne' (no_hits W hn hd hw g)

end
end SPR.N8
