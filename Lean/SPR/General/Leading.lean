import SPR.General.Projective
import SPR.General.Pole.Supports

/-!
# Opening an independent leading interval

Starting with any failed monic box, the new leading coordinate can
be opened by itself. The monic image fits inside a larger stable monic
box. As the original slice remains present, synthesis still fails.
-/

namespace SPR.General

open Polynomial WideBoxes Set
open scoped Topology

variable {n : ℕ}

/-- Exact support and failure for an ordinary box including its leading coordinate. -/
def RawFailsAt (S : Finset (Fin (n + 1))) : Prop :=
  ∃ K : RawBox n, K.Stable ∧ (∀ i, K.lower i < K.upper i ↔ i ∈ S) ∧
    ¬ ∃ b : ℝ[X], b.natDegree = n ∧ ∀ a, K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w

/-- The same powers plus the leading power, with no other changes of support. -/
def addLeader (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (S.map Fin.castSuccEmb)

@[simp] theorem mem_addLeader {S : Finset (Fin n)} {i : Fin n} :
    i.castSucc ∈ addLeader S ↔ i ∈ S := by
  simp [addLeader, Finset.mem_map, Fin.castSucc_ne_last]

theorem addLeader_card (S : Finset (Fin n)) : (addLeader S).card = S.card + 1 := by
  have h : Fin.last n ∉ S.map Fin.castSuccEmb := by
    simp [Finset.mem_map, Fin.castSucc_ne_last]
  rw [addLeader, Finset.card_insert_of_notMem h, Finset.card_map]

private theorem leader_room {K J : Box n}
    (h : ∀ i, J.lower i < K.lower i ∧ K.upper i < J.upper i) :
    ∃ u : ℝ, 1 < u ∧ ∀ i, J.lower i * u < K.lower i := by
  have hop : IsOpen {u : ℝ | ∀ i, J.lower i * u < K.lower i} := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite (fun i ↦
      isOpen_lt (continuous_const.mul continuous_id) continuous_const)
  have hmem : (1 : ℝ) ∈ {u : ℝ | ∀ i, J.lower i * u < K.lower i} :=
    fun i ↦ by simpa using (h i).1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hop 1 hmem
  refine ⟨1 + r/2, by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
  linarith

/-- Opening only the leading interval preserves failure and strict stability. -/
theorem FailsAt.add_leader {S : Finset (Fin n)} (h : FailsAt S) :
    RawFailsAt (addLeader S) := by
  obtain ⟨K, hs, hsupp, hno⟩ := h
  obtain ⟨J, hj, _, hout⟩ := K.exists_rational_outer hs
  obtain ⟨u, hu, hroom⟩ := leader_room hout
  have hpos (i : Fin n) : 0 < K.lower i := by
    have ha := K.contains_monicPoly K.lower (fun j ↦ ⟨le_rfl, K.ordered j⟩)
    rw [← coeff_monicPoly K.lower i]
    exact Hurwitz.hurwitz_coeff_pos (hs _ ha) (by rw [ha.1.leadingCoeff]; norm_num)
      _ (ha.2.1.symm ▸ i.isLt.le)
  let L : RawBox n := {
    lower := Fin.snoc K.lower (1 : ℝ)
    upper := Fin.snoc K.upper u
    positive := by
      intro i
      induction i using Fin.lastCases with
      | last => simp
      | cast j => simpa using hpos j
    ordered := by
      intro i
      induction i using Fin.lastCases with
      | last => simpa using hu.le
      | cast j => simpa using K.ordered j }
  refine ⟨L, L.stable_iff_projective.mpr ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hm, hd, r, _, _, hcoef⟩ := (L.projective_iff p).mp hp
    have ht : p.coeff n = 1 := by rw [← hd, coeff_natDegree, hm.leadingCoeff]
    have hr : 1 ≤ r ∧ r ≤ u := by
      simpa [L, coeff_C_mul, ht] using hcoef (Fin.last n)
    apply hj
    refine ⟨hm, hd, fun j ↦ ?_⟩
    have hc : K.lower j ≤ r * p.coeff j ∧ r * p.coeff j ≤ K.upper j := by
      simpa [L, coeff_C_mul] using hcoef j.castSucc
    have hcmp := hp.2.2.1 j.castSucc
    change 0 < p.coeff j at hcmp
    constructor
    · by_contra! hlt
      have ha : 0 < J.lower j := hcmp.trans hlt
      have hb := mul_lt_mul_of_pos_left hlt (zero_lt_one.trans_le hr.1)
      nlinarith only [hc.1, hb, hroom j, mul_le_mul_of_nonneg_right hr.2 ha.le]
    · exact (le_mul_of_one_le_left hcmp.le hr.1).trans (hc.2.trans (hout j).2.le)
  · intro i
    induction i using Fin.lastCases with
    | last => simp [L, addLeader, hu]
    | cast j => simp [L, hsupp j]
  · rintro ⟨b, hd, hb⟩
    apply hno
    refine ⟨b, hd, fun a ha ↦ hb a ⟨ha.2.1, fun i ↦ ?_⟩⟩
    induction i using Fin.lastCases with
    | last =>
      have ht : a.coeff n = 1 := by rw [← ha.2.1, coeff_natDegree, ha.1.leadingCoeff]
      simp [L, ht, hu.le]
    | cast j => simpa [L] using ha.2.2 j

/-- First open any necessary lower powers, then the leader. -/
theorem FailsAt.count_with_leader {S : Finset (Fin n)} (h : FailsAt S)
    {k : ℕ} (hl : S.card < k) (hu : k ≤ n + 1) :
    ∃ T : Finset (Fin (n + 1)), T.card = k ∧ Fin.last n ∈ T ∧ RawFailsAt T := by
  obtain ⟨R, hr, hf⟩ := h.count (k := k - 1) (by omega) (by omega)
  refine ⟨addLeader R, ?_, by simp [addLeader], hf.add_leader⟩
  rw [addLeader_card, hr]
  omega

end SPR.General
