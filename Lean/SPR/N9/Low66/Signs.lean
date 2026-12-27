import SPR.N9.Low66.Core

/-!
# A single strict sign split, including the zero case
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

include S

theorem opposite (h : testSign G) : xi G (L₀ G) < 0 :=
  lt_of_not_ge (fun h' => (obstruction S h).not_ge (at_z S h h').le)

theorem zero (h : gamma G S.a₀ ≤ 0) : gamma G S.a₀ < 0 := by
  have hs := mul_neg_of_pos_of_neg S.pos (opposite S (branch S h))
  exact neg_of_mul_neg_right (S.signed.trans hs) (sq_nonneg _)

theorem positive_branch (hp : 0 < gamma G S.a₀) :
    2*(W G-Z G) < gamma G S.a₀ ∧ 0 < xi G (L₀ G) := by
  have hx := basic S hp le_rfl
  have hh : 0 ≤ threshold G := le_of_not_gt (fun h => hx.not_ge (opposite S h).le)
  exact ⟨by linarith only [hh,gamma_low S],hx⟩

end
end SPR.N9.Low66
