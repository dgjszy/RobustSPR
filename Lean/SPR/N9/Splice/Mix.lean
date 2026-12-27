import SPR.N9.Splice.Nine

/-!
# Exchange at most once and skip one index
-/
namespace SPR.N9.Splice
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

/-- Each slot chooses the earlier list at index i, or the later list at index i+1.
In the latter case the reversed determinant restores parity. -/
theorem splice {u v : Fin 10 → ℝ} {p : ℝ[X]} {δ : ℝ → ℝ}
    (hu : StrictMono u) (hv : StrictMono v)
    (lag : ∀ i : Fin 9, u i.castSucc < v i.succ)
    (hp : p.natDegree ≤ 7)
    (front : ∀ i, 0 < δ (u i) → 0 ≤ (-1 : ℝ) ^ i.val * p.eval (u i))
    (back : ∀ i, δ (v i) < 0 → 0 ≤ (-1 : ℝ) ^ i.val * (-p.eval (v i)))
    (hit : 0 < δ (u 1) → p.eval (u 1) ≠ 0)
    (hit' : δ (v 2) < 0 → p.eval (v 2) ≠ 0)
    (fall : ∀ i j, u i < v j → δ (u i) ≤ 0 → δ (v j) < 0)
    (stay : ∀ i j, i < j → δ (u i) ≤ 0 → δ (u j) ≤ 0) : False := by
  let z (i : Fin 9) := if 0 < δ (u i.castSucc) then u i.castSucc else v i.succ
  have hm : StrictMono z := by
    intro i j hij
    have hc : i.castSucc < j.castSucc := hij
    dsimp only [z]
    split_ifs with hi hj hj
    · exact hu hc
    · exact (hu hc).trans (lag j)
    · exact (hj.not_ge (stay _ _ hc (le_of_not_gt hi))).elim
    · exact hv (Fin.succ_lt_succ_iff.mpr hij)
  have hn (i : Fin 9) : 0 ≤ (-1 : ℝ) ^ i.val * p.eval (z i) := by
    dsimp only [z]
    split
    · exact front _ (by assumption)
    next h =>
      have H := back _ (fall _ _ (lag i) (le_of_not_gt h))
      simpa only [Fin.val_succ,pow_succ,mul_neg_one,neg_mul_neg] using H
  have he := nine hm hp hn 1
  dsimp only [z] at he
  split at he
  · exact hit (by assumption) he
  next h => exact hit' (fall _ _ (lag 1) (le_of_not_gt h)) he

end
end SPR.N9.Splice
