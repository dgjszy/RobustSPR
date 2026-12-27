import SPR.N6.Two.Series
import SPR.General.Constant.Open

/-!
# Two moving powers exclude every lower degree after reflection
-/

namespace SPR.N6.Two

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Split Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

open General.Constant

/-- A solvable box can exclude all nonzero weak directions on the zero face. -/
theorem origin (hg : box.Solved) (hn : 6 ≤ n) (S : Finset (Fin (n + 1)))
    (hm : ∀ i : Fin (n + 1), i.val = 1 ∨ i.val = 4 → i ∈ S) :
    ∃ J : RawBox n, J.Stable ∧ J.Solved ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      ∀ b : ℝ[X], b ≠ 0 → b.natDegree ≤ n → b.coeff 0 = 0 →
        ∃ a, J.Contains a ∧ ∃ w : ℝ, w ≠ 0 ∧ ratioRe a b w < 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨J,h₀,hp,hf⟩ := sequence stable hg rejects (u := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  have ht := General.Constant.positions (D := fun i ↦ i = 1 ∨ i = 4)
    (by intros; omega) h₀ positions (fun k ↦ by
      obtain ⟨δ,hd,_,hx⟩ := hf k
      exact ⟨δ,hd,hx⟩)
  obtain ⟨hs,hw,hr⟩ := hp m
  obtain ⟨L,hL,hg',hm',hi⟩ := enlarge hs hw S (fun i he ↦ hm i ((ht _ _).mp he))
  refine ⟨L,hL,hg',hm',fun b hb hd hz ↦ ?_⟩
  obtain ⟨a,ha,wh⟩ := nonzero hr hs hb hd hz
  exact ⟨a,hi a ha,wh⟩

/-- Reverse the two required positions, keeping every other requested interval. -/
theorem proper (hg : box.Solved) (hn : 6 ≤ n) (S : Finset (Fin (n + 1)))
    (hm : ∀ i : Fin (n + 1), i.val = n - 1 ∨ i.val = n - 4 → i ∈ S) :
    ∃ J : RawBox n, J.Stable ∧ J.Solved ∧ (∀ i, J.lower i < J.upper i ↔ i ∈ S) ∧
      ∀ b : ℝ[X], b ≠ 0 → b.natDegree < n →
        ∃ a, J.Contains a ∧ ∃ w : ℝ, w ≠ 0 ∧ ratioRe a b w < 0 := by
  let T := Finset.univ.filter (fun i : Fin (n + 1) ↦ i.rev ∈ S)
  have he (i) : i ∈ T ↔ i.rev ∈ S := by simp [T]
  have ht (i : Fin (n + 1)) (hi : i.val = 1 ∨ i.val = 4) : i ∈ T := by
    apply (he _).mpr
    apply hm
    rw [Fin.val_rev]
    omega
  obtain ⟨J,hs,hw,hp,hr⟩ := origin hg hn T ht
  refine ⟨J.flip,RawBox.stable_flip hs,RawBox.solved_flip hs hw,
    fun i ↦ ?_,fun b hb hd ↦ ?_⟩
  · simpa only [RawBox.flip,he,Fin.rev_rev] using hp i.rev
  have hb' : reflect n b ≠ 0 := by
    intro hf
    apply hb
    have h : reflect n (reflect n b) = b := reflect_reflect
    simpa [hf] using h.symm
  have hd' : (reflect n b).natDegree ≤ n := natDegree_reflect_le.trans (max_le le_rfl hd.le)
  have hz : (reflect n b).coeff 0 = 0 := by
    rw [coeff_reflect,revAt_zero,coeff_eq_zero_of_natDegree_lt hd]
  obtain ⟨a,ha,w,hwe,hn⟩ := hr _ hb' hd' hz
  rw [RawBox.ratio_flip ha.1.le hd' hwe,reflect_reflect] at hn
  exact ⟨_,RawBox.mem_flip ha,_,neg_ne_zero.mpr (inv_ne_zero hwe),hn⟩

end
end SPR.N6.Two
