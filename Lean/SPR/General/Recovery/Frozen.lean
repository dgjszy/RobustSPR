import SPR.General.Recovery.Slots
import SPR.General.Recovery.Low

/-!
# Location of the frozen coordinates and uniqueness at low frequency
-/

namespace SPR.General.Recovery

noncomputable section

open Polynomial WideBoxes RadiusBound Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox n} {c d : ℝ}

/-- Both alternating endpoint classes contain a frozen coordinate. -/
def Anchored (K : RawBox n) : Prop :=
  (∃ i : Fin (n + 1), firstLower i.val ∧ K.lower i = K.upper i) ∧
  (∃ i : Fin (n + 1), ¬ firstLower i.val ∧ K.lower i = K.upper i)

theorem Gains.anchored (h : Gains K J c d) (ha : Anchored K) : Scaled K J := by
  obtain ⟨⟨i,hi,he⟩,⟨j,hj,hf⟩⟩ := ha
  apply h.eq
  apply le_antisymm
  · apply le_of_mul_le_mul_right _ (K.positive i)
    simpa only [(h.arrays i).1,(h.arrays i).2,if_pos hi,← he] using J.ordered i
  apply le_of_mul_le_mul_right _ (K.positive j)
  simpa only [(h.arrays j).1,(h.arrays j).2,if_neg hj,← hf] using J.ordered j

/-- One coordinate known to be frozen in both inputs is enough. -/
theorem Gains.shared (h : Gains K J c d) {i : Fin (n + 1)}
    (hk : K.lower i = K.upper i) (hj : J.lower i = J.upper i) : Scaled K J := by
  apply h.eq
  apply mul_right_cancel₀ (K.positive i).ne'
  rw [(h.arrays i).1,(h.arrays i).2,← hk] at hj
  by_cases hi : firstLower i.val
  · simpa only [if_pos hi] using hj
  simpa only [if_neg hi] using hj.symm

theorem Gains.distinct (h : Gains K J c d) (hne : c ≠ d) : ¬ Scaled K J := by
  rintro ⟨u,_,hu⟩
  have he := (h.arrays 0).1.symm.trans (hu 0).1
  have hf := (h.arrays 0).2.symm.trans (hu 0).2
  have h₀ : firstLower (0 : Fin (n + 1)).val := Or.inl rfl
  rw [if_pos h₀] at he hf
  exact hne ((mul_right_cancel₀ (K.positive 0).ne' he).trans
    (mul_right_cancel₀ ((K.positive 0).trans_le (K.ordered 0)).ne' hf).symm)

/-- Gain of the lower endpoint, with the class v chosen to shrink. -/
private def gain (r : ℝ) (v : Bool) (i : Fin (n + 1)) :=
  if decide (firstLower i.val) = v then r else 1

private theorem room (K : RawBox n) (v : Bool)
    (hw : ∀ i : Fin (n + 1), decide (firstLower i.val) = v → K.lower i < K.upper i) :
    ∃ r : ℝ, 1 < r ∧ ∀ i,
      gain r v i * K.lower i < gain r (!v) i * K.upper i := by
  have ho : IsOpen {r : ℝ | ∀ i : Fin (n + 1),
      decide (firstLower i.val) = v → r * K.lower i < K.upper i} := by
    simp only [setOf_forall]
    refine isOpen_iInter_of_finite (fun i ↦ isOpen_iInter_of_finite (fun _ ↦ ?_))
    exact isOpen_lt (continuous_id.mul continuous_const) continuous_const
  have h₁ : (1 : ℝ) ∈ {r : ℝ | ∀ i : Fin (n + 1),
      decide (firstLower i.val) = v → r * K.lower i < K.upper i} := by
    intro i hi
    simpa using hw i hi
  obtain ⟨r,hp,hr⟩ := Metric.isOpen_iff.mp ho 1 h₁
  let s := 1 + r / 2
  have hs : 1 < s := lt_add_of_pos_right _ (half_pos hp)
  have ht : s ∈ Metric.ball (1 : ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hs)]
    unfold s
    linarith
  refine ⟨s,hs,fun i ↦ ?_⟩
  by_cases hi : decide (firstLower i.val) = v
  · simpa [gain,hi] using hr ht i hi
  have he : decide (firstLower i.val) = !v := by
    cases v <;> cases ha : decide (firstLower i.val) <;> simp_all
  have hu := mul_lt_mul_of_pos_right hs ((K.positive i).trans_le (K.ordered i))
  rw [one_mul] at hu
  simpa only [gain,if_neg hi,if_pos he,one_mul] using (K.ordered i).trans_lt hu

private theorem wide_class (ha : ¬ Anchored K) :
    ∃ v : Bool, ∀ i : Fin (n + 1), decide (firstLower i.val) = v → K.lower i < K.upper i := by
  by_cases h : ∃ i : Fin (n + 1), firstLower i.val ∧ K.lower i = K.upper i
  · exact ⟨false,fun i hi ↦ (K.ordered i).lt_of_ne
      (fun he ↦ ha ⟨h,i,of_decide_eq_false hi,he⟩)⟩
  exact ⟨true,fun i hi ↦ (K.ordered i).lt_of_ne (fun he ↦ h ⟨i,of_decide_eq_true hi,he⟩)⟩

/-- Without the two anchors there is a genuinely different full box
with the same low data. -/
theorem change (ha : ¬ Anchored K) :
    ∃ J : RawBox n, (∀ i, J.lower i < J.upper i) ∧
      ∃ c d, Gains K J c d ∧ c ≠ d := by
  obtain ⟨v,hv⟩ := wide_class ha
  obtain ⟨r,hr,hu⟩ := room K v hv
  have hp := zero_lt_one.trans hr
  let J : RawBox n := {
    lower i := gain r v i * K.lower i
    upper i := gain r (!v) i * K.upper i
    ordered i := (hu i).le
    positive i := mul_pos (by unfold gain; split <;> positivity) (K.positive i) }
  refine ⟨J,hu,?_⟩
  cases v
  · refine ⟨1,r,of_arrays one_pos hp ?_,hr.ne⟩
    intro i
    by_cases hi : firstLower i.val <;> simp [J,gain,hi]
  refine ⟨r,1,of_arrays hp one_pos ?_,hr.ne'⟩
  intro i
  by_cases hi : firstLower i.val <;> simp [J,gain,hi]

/-- Each adjacent pair 2j and 2j+1 contains one of each class. -/
theorem sparse {S : Finset (Fin (n + 1))} (hm : ∀ i, K.lower i < K.upper i → i ∈ S)
    (hk : S.card < (n + 1) / 2) : Anchored K := by
  by_contra ha
  obtain ⟨v,hv⟩ := wide_class ha
  have pick (j : Fin ((n + 1) / 2)) :
      ∃ i : ↥S, i.val.val / 2 = j.val := by
    let l : Fin (n + 1) := ⟨2 * j.val,by omega⟩
    let u : Fin (n + 1) := ⟨2 * j.val + 1,by omega⟩
    have hp : firstLower l.val ↔ ¬ firstLower u.val := by
      simp only [firstLower,l,u]
      omega
    by_cases h : decide (firstLower l.val) = v
    · exact ⟨⟨l,hm _ (hv l h)⟩,by dsimp [l]; omega⟩
    have hu : decide (firstLower u.val) = v := by
      cases v <;> by_cases hb : firstLower u.val <;> simp [hp,hb] at h ⊢
    exact ⟨⟨u,hm _ (hv u hu)⟩,by dsimp [u]; omega⟩
  choose f hf using pick
  have hi : Function.Injective f := by
    intro i j he
    exact Fin.ext (by rw [← hf i,← hf j,he])
  have hh := Fintype.card_le_of_injective f hi
  exact hk.not_ge (by simpa using hh)

end
end SPR.General.Recovery
