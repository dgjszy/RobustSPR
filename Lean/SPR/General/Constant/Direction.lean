import SPR.General.Lift.Test

/-!
# A strict high direction solves a whole interval of leading extensions
-/

namespace SPR.General.Constant

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

private def leading (b : ℝ[X]) (x : RowSpace n × ℝ) :=
  compactRow (n := n + 1) b x.2 (Fin.last (n + 1))

private def base (b : ℝ[X]) (x : RowSpace n × ℝ) :=
  rowDot (compactRow (n := n + 1) b x.2) (Fin.snoc x.1 (0 : ℝ) : RowSpace (n + 1))

private theorem read (b : ℝ[X]) (x : RowSpace n × ℝ) (e : ℝ) :
    base b x + e * leading b x =
      rowDot (compactRow (n := n + 1) b x.2) (Fin.snoc x.1 e : RowSpace (n + 1)) := by
  simp [base,leading,rowDot,Fin.sum_univ_castSucc,mul_comm]

private theorem physical (hd : b.natDegree = n + 1) (v : RowSpace n) (e w : ℝ) :
    let x := (v,w^2 / (1 + w^2))
    base b x + e * leading b x =
      Segment.pairing (polynomial v + C e * X^(n + 1)) b w / (1 + w^2)^(n + 1) := by
  have he : numeratorPoly (n := n + 1) (Fin.snoc v e) = polynomial v + C e * X^(n + 1) := by
    simp [polynomial,numeratorPoly,Fin.sum_univ_castSucc]
  dsimp only
  rw [read,rowDot_at_frequency hd.le,he]
  congr 1
  simp [Segment.pairing,Complex.mul_re]
  ring

private theorem continuous_leading (b : ℝ[X]) :
    Continuous (fun x : RowSpace n × ℝ ↦ leading b x) := by
  unfold leading compactRow
  fun_prop

private theorem continuous_base (b : ℝ[X]) :
    Continuous (fun x : RowSpace n × ℝ ↦ base b x) := by
  simp only [base,rowDot,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last, mul_zero,
    add_zero,compactRow]
  fun_prop

private theorem last_pos (hp : RawBox.Positive n b) (v : RowSpace n) :
    0 < leading b (v,1) := by
  have he := read b (v,1) 1
  simp only [base,rowDot_compactRow_one hp.degree.le,Fin.snoc_last,zero_mul,zero_add,
    one_mul] at he
  rw [he,← hp.degree,coeff_natDegree]
  exact hp.top

/-- For a fixed higher numerator, the only lost strictness is at infinity.
The newly added denominator term is strictly beneficial there. -/
theorem direction (hs : K.Stable) (hp : RawBox.Positive n b)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w) :
    ∃ r : ℝ, 0 < r ∧ ∀ e, ∀ he : 0 < e, e < r →
      (K.extend e he).Stable ∧
        ∀ a, (K.extend e he).Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  let D := (Icc K.lower K.upper ×ˢ Icc (0 : ℝ) 1) ∩ {x | leading b x ≤ 0}
  have hc : IsCompact D := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_leading b) continuous_const)
  have ho : IsOpen {e : ℝ | ∀ x ∈ D, 0 < base b x + e * leading b x} := by
    apply isOpen_universal_compact hc
      (p := fun y : ℝ × (RowSpace n × ℝ) ↦ 0 < base b y.2 + y.1 * leading b y.2)
    apply isOpen_lt continuous_const
    exact ((continuous_base b).comp continuous_snd).add
      (continuous_fst.mul ((continuous_leading b).comp continuous_snd))
  have hf (v : RowSpace n) (hv : v ∈ Icc K.lower K.upper) (w : ℝ) :
      0 < base b (v,w^2 / (1 + w^2)) := by
    have ha := K.contains_polynomial v (fun i ↦ ⟨hv.1 i,hv.2 i⟩)
    have hh := (Segment.frequencySPR_iff_pairing_pos (hs _ ha)).mp (hw _ ha) w
    simpa only [zero_mul,add_zero,map_zero] using
      (show 0 < base b (v,w^2 / (1 + w^2)) + 0 * leading b (v,w^2 / (1 + w^2)) by
        rw [physical hp.degree]
        simpa using div_pos hh (by positivity : (0 : ℝ) < (1 + w^2)^(n + 1)))
  have hz : ∀ x ∈ D, 0 < base b x + 0 * leading b x := by
    rintro ⟨v,u⟩ ⟨⟨hv,hu⟩,hl⟩
    change u ∈ Icc (0 : ℝ) 1 at hu
    simp only [zero_mul,add_zero]
    rcases hu.2.eq_or_lt with rfl | h
    · exact (hl.not_gt (last_pos hp v)).elim
    obtain ⟨w,rfl⟩ := finite_compactification_surj hu.1 h
    exact hf v hv w
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho 0 hz
  obtain ⟨u,hu,hstab⟩ := K.stable_extend hs
  refine ⟨min r u,lt_min hr hu,fun e he ht ↦ ?_⟩
  have hs' := hstab e he (lt_min_iff.mp ht).2
  refine ⟨hs',fun a ha ↦ (Segment.frequencySPR_iff_pairing_pos (hs' _ ha)).mpr ?_⟩
  intro w
  obtain ⟨p,hp',rfl⟩ := (K.contains_extend he _).mp ha
  let v : RowSpace n := fun i ↦ p.coeff i
  have hv : v ∈ Icc K.lower K.upper := ⟨fun i ↦ (hp'.2 i).1,fun i ↦ (hp'.2 i).2⟩
  let x := (v,w^2 / (1 + w^2))
  have ha : 0 < base b x + e * leading b x := by
    rcases le_or_gt (leading b x) 0 with h | h
    · apply hball (show e ∈ Metric.ball (0 : ℝ) r by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]
        exact (lt_min_iff.mp ht).1) x
      exact ⟨⟨hv,by dsimp [x]; constructor <;> first | positivity |
        exact (div_le_one (by positivity)).mpr (by linarith)⟩,h⟩
    exact add_pos (hf _ hv _) (mul_pos he h)
  have heq : polynomial v = p := numeratorPoly_eq_of_degree hp'.1.le
  have hf' := physical hp.degree v e w
  dsimp only at hf'
  rw [heq] at hf'
  rw [← div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (1 + w^2)^(n + 1)),← hf']
  exact ha

end
end SPR.General.Constant
