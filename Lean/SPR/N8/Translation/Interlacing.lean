import SPR.N8.SignedEvaluation
import SPR.General.Interlacing

/-!
# Stability under a common translation of both axis intervals

For every ordinary monic member the two endpoint roots of each translated
band enclose a root of the corresponding axis. Closed bands are sufficient.
The strict gaps between bands give a positive-residue Hurwitz certificate.
-/

namespace SPR.N8

open Polynomial Set SPR.General SPR.General.RadiusBound

noncomputable section

private theorem reflect_degree (p : ℝ[X]) : (p.comp (-X)).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [WideBoxes.coeff_reflect_argument, coeff_eq_zero_of_natDegree_lt hi, mul_zero]

/-- The axis convention is positive squared frequency. Reversing its sign
gives the ordinary even and odd coefficient blocks for the residue criterion. -/
theorem hurwitz_of_octic_bands {a : ℝ[X]} (ha : a.Monic) (hd : a.natDegree = 8)
    (ht : 0 < a.coeff 7) (e : Fin 4 → ℝ) (o : Fin 3 → ℝ)
    (he : ∀ i, 0 < e i) (hio : ∀ j, e j.castSucc < o j ∧ o j < e j.succ)
    (heval : ∀ i, (evenAxis a).eval (e i) = 0)
    (hoval : ∀ j, (oddAxis a).eval (o j) = 0) : IsHurwitz a := by
  let E := (evenAxis a).comp (-X)
  let O := (oddAxis a).comp (-X)
  have hE : E.natDegree ≤ 4 := (reflect_degree _).trans (evenAxis_degree_le hd.le)
  have hO : O.natDegree ≤ 3 := (reflect_degree _).trans (oddAxis_degree_le hd.le)
  have hE4 : E.coeff 4 = 1 := by
    have h8 : a.coeff 8 = 1 := by rw [← hd, coeff_natDegree, ha.leadingCoeff]
    norm_num [E, WideBoxes.coeff_reflect_argument, coeff_evenAxis, h8]
  have hO3 : 0 < O.coeff 3 := by
    norm_num [O, WideBoxes.coeff_reflect_argument, coeff_oddAxis, ht]
  have hmE : E.Monic := by
    rw [Monic, leadingCoeff, hE.antisymm (le_natDegree_of_ne_zero (hE4 ▸ one_ne_zero)), hE4]
  have hmO : 0 < O.leadingCoeff := by
    rw [leadingCoeff, hO.antisymm (le_natDegree_of_ne_zero hO3.ne')]
    exact hO3
  have hme : StrictMono e :=
    Fin.strictMono_iff_lt_succ.mpr fun j ↦ (hio j).1.trans (hio j).2
  have hmo : StrictMono o := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact (hio i.castSucc).2.trans (hio i.succ).1
  have hEf := factor_of_distinct_roots hmE.ne_zero hE (fun i ↦ -e i)
    (fun _ _ h ↦ hme.injective (neg_inj.mp h)) (fun i ↦ by simpa [E] using heval i)
  have hOf := factor_of_distinct_roots (leadingCoeff_ne_zero.mp hmO.ne') hO (fun i ↦ -o i)
    (fun _ _ h ↦ hmo.injective (neg_inj.mp h)) (fun i ↦ by simpa [O] using hoval i)
  simp only [hmE.leadingCoeff, C_1, one_mul, C_neg, sub_neg_eq_add] at hEf
  simp only [C_neg, sub_neg_eq_add] at hOf
  have hasm : a = E.comp (X^2) + X * O.comp (X^2) := (assemble_axes a).symm
  rw [hasm, hEf]
  refine hurwitz_of_positive_residues e he hme.injective O ?_ ?_
  · exact (degree_le_of_natDegree_le hO).trans_lt (by norm_num)
  · intro i
    rw [hOf]
    exact positive_residues_of_interlacing e o hme hio hmO i

variable {K : Box 8} (hs : K.Stable)

/-- The first lower even root sets the maximal translation. -/
def firstEven : ℝ := bandPoint hs 0 false

theorem firstEven_pos : 0 < firstEven hs := bandPoint_pos hs _ _

/-- At a given band choose the even axis for even indices and the odd
axis for odd indices. -/
def bandAxis (j : Fin 7) (a : ℝ[X]) : ℝ[X] :=
  if j.val % 2 = 0 then evenAxis a else oddAxis a

/-- The two actual endpoint axes of a band. -/
def bandEnd (K : Box 8) (j : Fin 7) (u : Bool) : ℝ[X] :=
  if j.val % 2 = 0 then evenEnd K u else oddEnd K u

theorem bandEnd_root (j : Fin 7) (u : Bool) :
    (bandEnd K j u).eval (bandPoint hs j u) = 0 := by
  have h := bandPoint_values hs j u u
  unfold bandEnd
  split_ifs at h ⊢ <;> exact h.1

variable (hf : ¬ K.HasSPR) {c : ℝ}

include hf

theorem firstEven_le_band (j : Fin 7) (u : Bool) : firstEven hs ≤ bandPoint hs j u :=
  (sourceRootEvents_strictMono hs hf).monotone (Fin.zero_le _)

/-- An actual member trapped between a pair of translated ends has a
root inside the translated closed band. The inequality direction depends
on the band and the two physical endpoints may be attained. -/
theorem root_in_translated_band (hc : c ≤ firstEven hs) (j : Fin 7) (p : ℝ[X])
    (hb : ∀ t : ℝ, 0 ≤ t → (bandEnd K j false).eval (t+c) ≤ p.eval t ∧
      p.eval t ≤ (bandEnd K j true).eval (t+c)) :
    ∃ x ∈ Icc (bandPoint hs j (quadrantOddNegative j) - c)
      (bandPoint hs j (!quadrantOddNegative j) - c), p.eval x = 0 := by
  let y (u : Bool) := bandPoint hs j u - c
  have hy (u : Bool) : 0 ≤ y u := sub_nonneg.mpr (hc.trans (firstEven_le_band hs hf _ _))
  have hl := (hb _ (hy false)).1
  have hr := (hb _ (hy true)).2
  dsimp only [y] at hl hr
  rw [sub_add_cancel, bandEnd_root] at hl hr
  have ord : y (quadrantOddNegative j) ≤ y (!quadrantOddNegative j) := by
    apply sub_le_sub_right
    apply (sourceRootEvents_strictMono hs hf).monotone
    rw [Fin.le_def]
    simp [rootIndex]
  cases hu : quadrantOddNegative j
  · rw [hu] at ord
    exact intermediate_value_Icc' ord p.continuous.continuousOn ⟨hr, hl⟩
  · rw [hu] at ord
    exact intermediate_value_Icc ord p.continuous.continuousOn ⟨hr, hl⟩

/-- At the closed endpoint, require the actual member to have positive constant. -/
theorem hurwitz_of_shifted_bounds (hc : c ≤ firstEven hs) {a : ℝ[X]}
    (hz : c = firstEven hs → 0 < a.coeff 0)
    (ha : a.Monic) (hd : a.natDegree = 8) (ht : 0 < a.coeff 7)
    (hb : ∀ j : Fin 7, ∀ t : ℝ, 0 ≤ t →
      (bandEnd K j false).eval (t+c) ≤ (bandAxis j a).eval t ∧
      (bandAxis j a).eval t ≤ (bandEnd K j true).eval (t+c)) : IsHurwitz a := by
  choose x hx hr using fun j ↦ root_in_translated_band hs hf hc j (bandAxis j a) (hb j)
  have hm : StrictMono x := by
    intro i j hij
    refine (hx i).2.trans_lt (lt_of_lt_of_le ?_ (hx j).1)
    apply sub_lt_sub_right
    apply sourceRootEvents_strictMono hs hf
    rw [Fin.lt_def]
    dsimp only [rootIndex]
    split_ifs <;> omega
  have hp₀ : 0 < x 0 := by
    rcases hc.eq_or_lt with he | he
    · apply lt_of_le_of_ne ((sub_nonneg.mpr (hc.trans (firstEven_le_band hs hf 0 _))).trans
        (hx 0).1)
      intro hx₀
      have hh : (evenAxis a).eval (x 0) = 0 := hr 0
      rw [← hx₀,← coeff_zero_eq_eval_zero,coeff_evenAxis] at hh
      simp [show a.coeff 0 ≠ 0 from (hz he).ne'] at hh
    · exact (sub_pos.mpr (he.trans_le (firstEven_le_band hs hf 0 _))).trans_le (hx 0).1
  have hp (i : Fin 7) : 0 < x i := hp₀.trans_le (hm.monotone (Fin.zero_le i))
  let e (i : Fin 4) := x ⟨2*i.val, by omega⟩
  let o (j : Fin 3) := x ⟨2*j.val+1, by omega⟩
  apply hurwitz_of_octic_bands ha hd ht e o (fun _ ↦ hp _)
  · intro j
    exact ⟨hm (Fin.lt_def.mpr (by simp)), hm (Fin.lt_def.mpr (by simp; omega))⟩
  · intro i
    have he := hr ⟨2*i.val, by omega⟩
    simpa [bandAxis, e] using he
  · intro j
    have ho := hr ⟨2*j.val+1, by omega⟩
    simpa [bandAxis, o, show (2*j.val+1)%2 ≠ 0 by omega] using ho

end
end SPR.N8
