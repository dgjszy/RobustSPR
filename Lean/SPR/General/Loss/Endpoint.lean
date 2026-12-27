import SPR.General.Loss.Equivalence

/-!
# Inserting active physical endpoints

A change of support always carries the weights of the new Lagrange relation.
For odd orders, the signs forced by the two endpoint rows are compatible.
One may select both whenever both coefficients of the reference vanish.
-/

namespace SPR.General.Loss

open Polynomial

noncomputable section

variable {n : ℕ} {K : Box n} {b : ℝ[X]}

namespace Alternating

variable (A : Alternating K b)

theorem last_sign : 0 < A.phase * (A.row (Fin.last n)).scale := by
  simpa only [Fin.val_last,Nat.sub_self,pow_zero,one_mul] using A.signed (Fin.last n)

theorem first_sign (ho : Odd n) : 0 < A.phase * -(A.row 0).scale := by
  simpa only [Fin.val_zero,Nat.sub_zero,ho.neg_one_pow,neg_one_mul] using A.signed 0

theorem phase_ne : A.phase ≠ 0 := left_ne_zero_of_mul A.last_sign.ne'

theorem phase_at_zero (ho : Odd n) (hz : A.nodes 0 = 0) : 0 < A.phase :=
  pos_of_mul_pos_left (A.first_sign ho) (neg_pos.mpr ((A.row 0).origin hz).2).le

theorem phase_at_one (hz : A.nodes (Fin.last n) = 1) : 0 < A.phase :=
  pos_of_mul_pos_left A.last_sign ((A.row (Fin.last n)).infinity hz).2.le

theorem positive {i : Fin (n + 1)} (hi : 0 < i.val) : 0 < A.nodes i :=
  ((A.row 0).axis.1).trans_lt (A.ordered (show 0 < i from hi))

theorem below_one {i : Fin (n + 1)} (hi : i.val < n) : A.nodes i < 1 :=
  (A.ordered (show i < Fin.last n from hi)).trans_le (A.row (Fin.last n)).axis.2

include A in
/-- With the correct initial sign it suffices to replace the first row.
Otherwise shift the original list right one place. -/
theorem insert_zero (ho : Odd n) (z : Row K b) (hz : z.coord = 0) :
    ∃ B : Alternating K b, B.nodes 0 = 0 := by
  have hz' := (z.origin hz).2
  rcases lt_or_gt_of_ne A.phase_ne with h | h
  · have hp : 0 < A.nodes 0 := lt_of_le_of_ne (A.row 0).axis.1
      (fun he ↦ h.not_gt (A.phase_at_zero ho he.symm))
    let pred (i : Fin (n + 1)) : Fin (n + 1) := ⟨i.val - 1,by omega⟩
    let r (i : Fin (n + 1)) := if i.val = 0 then z else A.row (pred i)
    have hr : StrictMono (fun i ↦ (r i).coord) := by
      intro i j hij
      have hj : j.val ≠ 0 := by omega
      dsimp only [r]
      rw [if_neg hj]
      split
      · rw [hz]
        exact hp.trans_le (A.ordered.monotone (Fin.zero_le _))
      · exact A.ordered (show pred i < pred j from Fin.mk_lt_mk.mpr (by omega))
    have hs (i : Fin (n + 1)) : 0 < -A.phase * ((-1 : ℝ) ^ (n - i.val) * (r i).scale) := by
      dsimp only [r]
      split
      · next hi =>
          rw [hi,Nat.sub_zero,ho.neg_one_pow,neg_one_mul]
          exact mul_pos (neg_pos.mpr h) (neg_pos.mpr hz')
      · have hi : n - (pred i).val = n - i.val + 1 := by dsimp [pred]; omega
        have ha := A.signed (pred i)
        rw [hi,pow_succ,mul_neg_one,neg_mul,mul_neg] at ha
        rw [neg_mul]
        exact ha
    exact ⟨⟨r,-A.phase,hr,hs⟩,hz⟩
  · let r (i : Fin (n + 1)) := if i.val = 0 then z else A.row i
    have hr : StrictMono (fun i ↦ (r i).coord) := by
      intro i j hij
      have hj : j.val ≠ 0 := by omega
      dsimp only [r]
      rw [if_neg hj]
      split
      · rw [hz]
        exact A.positive (by omega)
      · exact A.ordered hij
    have hs (i : Fin (n + 1)) : 0 < A.phase * ((-1 : ℝ) ^ (n - i.val) * (r i).scale) := by
      dsimp only [r]
      split
      · next hi =>
          rw [hi,Nat.sub_zero,ho.neg_one_pow,neg_one_mul]
          exact mul_pos h (neg_pos.mpr hz')
      · exact A.signed i
    exact ⟨⟨r,A.phase,hr,hs⟩,hz⟩

/-- Inserting the last row retains a selected origin at every odd order. -/
theorem insert_one (ho : Odd n) (hn : 0 < n) (z : Row K b) (hz : z.coord = 1) :
    ∃ B : Alternating K b, B.nodes (Fin.last n) = 1 ∧ (A.nodes 0 = 0 → B.nodes 0 = 0) := by
  have hz' := (z.infinity hz).2
  rcases lt_or_gt_of_ne A.phase_ne with h | h
  · have hp : A.nodes (Fin.last n) < 1 := lt_of_le_of_ne (A.row _).axis.2
      (fun he ↦ h.not_gt (A.phase_at_one he))
    let r (i : Fin (n + 1)) :=
      if hi : i.val = n then z else A.row ⟨i.val + 1,by omega⟩
    have hr : StrictMono (fun i ↦ (r i).coord) := by
      intro i j hij
      have hi : i.val ≠ n := by omega
      dsimp only [r]
      rw [dif_neg hi]
      split
      · rw [hz]
        exact (A.ordered.monotone (Fin.le_last _)).trans_lt hp
      · exact A.ordered (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hij))
    have hs (i : Fin (n + 1)) : 0 < -A.phase * ((-1 : ℝ) ^ (n - i.val) * (r i).scale) := by
      dsimp only [r]
      split
      · next hi =>
          rw [hi,Nat.sub_self,pow_zero,one_mul]
          exact mul_pos (neg_pos.mpr h) hz'
      · next hi =>
          rw [show n - i.val = n - (i.val + 1) + 1 by omega,pow_succ,mul_neg_one,
            neg_mul,neg_mul,mul_neg,neg_neg]
          exact A.signed ⟨i.val + 1,by omega⟩
    exact ⟨⟨r,-A.phase,hr,hs⟩,by simp [nodes,r,hz],
      fun he ↦ (h.not_gt (A.phase_at_zero ho he)).elim⟩
  · let r (i : Fin (n + 1)) := if i.val = n then z else A.row i
    have hr : StrictMono (fun i ↦ (r i).coord) := by
      intro i j hij
      have hi : i.val ≠ n := by omega
      dsimp only [r]
      rw [if_neg hi]
      split
      · rw [hz]
        exact A.below_one (by omega)
      · exact A.ordered hij
    have hs (i : Fin (n + 1)) : 0 < A.phase * ((-1 : ℝ) ^ (n - i.val) * (r i).scale) := by
      dsimp only [r]
      split
      · next hi =>
          rw [hi,Nat.sub_self,pow_zero,one_mul]
          exact mul_pos h hz'
      · exact A.signed i
    refine ⟨⟨r,A.phase,hr,hs⟩,by simp [nodes,r,hz],?_⟩
    change A.nodes 0 = 0 → (r 0).coord = 0
    dsimp only [r,Fin.val_zero]
    rw [if_neg hn.ne]
    exact id

end Alternating

end
end SPR.General.Loss

