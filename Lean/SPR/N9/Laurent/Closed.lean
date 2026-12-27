import SPR.N9.Laurent.Frame

/-!
# Closing the top edge for a constant odd width
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

open Set Tail56.Price

private theorem continuous_q (b : Bool) (z : ℝ) (i : ℕ) :
    Continuous fun k => q b z k i := by
  rcases i with _|_|_|_|_|_|_|i <;> cases b <;>
    simp only [q,Bool.false_eq_true,if_false,if_true] <;> fun_prop

private theorem closed_form (b : Bool) (z w γ : ℝ) : IsClosed
    {k | (∀ i, 0 ≤ A b z w k i) ∧ ∀ i j, 0 ≤ row b z w k γ i j} := by
  have ha (i : Fin 5) : Continuous fun k => A b z w k i :=
    ((continuous_const.mul (continuous_q b z _)).add
      (continuous_const.mul (continuous_q b z _))).sub (continuous_q b z _)
  have hb (i : Fin 5) : Continuous fun k => B b z w k i :=
    (continuous_const.mul (continuous_q b z _)).add (continuous_q b z _)
  have hr (i j : Fin 5) : Continuous fun k => row b z w k γ i j :=
    (((continuous_const.mul (ha i)).add (hb i)).add
      (continuous_const.mul (ha j))).add (hb j)
  simp only [setOf_and,setOf_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (ha i)).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const (hr i j))

theorem closedPrice (b : Bool) {z w k : ℝ} (hw : 0 < w) (hz : w < z) (hu : z < 1)
    (he : if b then 0 ≤ k ∧ k ≤ 4 else w / (z - w) - z / (1 - z) < k ∧ k ≤ 3) :
    (∀ i, 0 ≤ A b z w k i) ∧ ∀ i j, 0 ≤ row b z w k (Tail56.gamma b w) i j := by
  let l := if b then 0 else w / (z - w) - z / (1 - z)
  let r : ℝ := if b then 4 else 3
  have hs : l < r ∧ k ∈ Icc l r := by
    cases b <;>
    simp only [Bool.false_eq_true,if_true,if_false,l,r,mem_Icc] at he ⊢
    · exact ⟨he.1.trans_le he.2,he.1.le,he.2⟩
    · exact ⟨by norm_num,he⟩
  have hh : k ∈ closure (Ico l r) := by rw [closure_Ico hs.1.ne]; exact hs.2
  apply closure_minimal _ (closed_form b z w (Tail56.gamma b w)) hh
  intro t ht
  apply positive b hw hz hu
  cases b <;> simpa [l,r] using ht

end
end SPR.N9.Laurent

