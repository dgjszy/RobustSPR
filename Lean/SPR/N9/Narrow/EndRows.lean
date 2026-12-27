import SPR.N9.Narrow.Affine

/-!
# Reduction of a whole list of unsigned rows to a range of counts
-/

namespace SPR.N9.Billing

noncomputable section

open Narrow

namespace Site

variable (S : Site)


def inRange (x : ℝ) := 0 ≤ x ∧ x ≤ S.V

theorem end_rows (l : List ℝ) (s k : ℕ) (P : Triple)
    (hv : ∀ x ∈ l, S.inRange x)
    (h : ∀ j, k ≤ j → j ≤ k + l.length → 0 ≤ S.assess (S.layer s j * P)) :
    0 ≤ S.assess (S.layer s k * P * (l.map S.entry).prod) := by
  induction l generalizing k with
  | nil => simpa using h k le_rfl le_rfl
  | cons x l ih =>
    obtain ⟨hn,hx⟩ := hv x List.mem_cons_self
    have ht (y : ℝ) (hy : y ∈ l) : S.inRange y := hv y (List.mem_cons_of_mem x hy)
    rw [List.map_cons,List.prod_cons,mul_comm (S.entry x),← mul_assoc]
    apply S.entry_test _ hn hx
    · exact ih k ht (fun j hj hj' => h j hj (by simp only [List.length_cons]; omega))
    have he := ih (k + 1) ht (fun j hj hj' =>
      h j (by omega) (by simp only [List.length_cons]; omega))
    rw [S.next_layer] at he
    convert he using 2
    ac_rfl

theorem three_pairs (P : Triple)
    (h : ∀ x y w, S.inRange x → S.inRange y → S.inRange w →
      0 ≤ S.assess (P * S.pairedAt x * S.pairedAt y * S.pairedAt w)) :
    0 ≤ S.assess (P * (S.part S.J S.L₁ * S.part S.K S.y * S.part S.V S.y)) := by
  rw [← mul_assoc,← mul_assoc]
  apply S.pair_test _ S.yn S.yV.le le_rfl
  intro w hw hw'
  rw [mul_right_comm]
  apply S.pair_test _ S.yn S.yK S.KV.le
  intro y hy hy'
  rw [mul_right_comm _ (S.part S.J S.L₁),mul_right_comm _ (S.part S.J S.L₁)]
  apply S.pair_test _ S.Lp.le S.LJ.le S.JV.le
  intro x hx hx'
  convert h x y w ⟨hx,hx'⟩ ⟨hy,hy'⟩ ⟨hw,hw'⟩ using 2
  ac_rfl

end Site

end
end SPR.N9.Billing

