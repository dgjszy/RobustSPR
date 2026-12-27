import SPR.N9.Residues.Shape

/-!
# Adding one known pole at the left
-/
namespace SPR.N9.Residues
noncomputable section

open Polynomial SPR.General.RadiusBound

variable {n : ℕ} {x : Fin n → ℝ} {L : ℝ[X]} {t : ℝ}

theorem Alternates.cons (h : Alternates x L) (ht : ∀ i, t < x i)
    (hs : 0 < (-1 : ℝ) ^ n * L.eval t) :
    Alternates (Fin.cons t x : Fin (n+1) → ℝ) L := by
  constructor
  · intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun h => False.elim (lt_irrefl _ h)
    · intro _
      simpa using ht _
    · exact fun h => False.elim (not_lt_of_ge (Fin.zero_le _) h)
    · intro hij
      simpa using h.mono (Fin.succ_lt_succ_iff.mp hij)
  intro i
  induction i using Fin.cases with
  | zero => simpa using hs
  | succ i =>
    rw [Fin.cons_succ,Fin.val_succ,show n + 1 - 1 - (i.val + 1) = n - 1 - i.val by omega]
    exact h.sign i

theorem cons_product (t : ℝ) (x : Fin n → ℝ) :
    nodeProduct (Fin.cons t x : Fin (n+1) → ℝ) = (X - C t) * nodeProduct x := by
  simp only [nodeProduct,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

end
end SPR.N9.Residues
