import SPR.N9.Limit.Sample

/-!
# One degree-eight test on the ten actual positive positions
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Sample

variable (s : Sample K)

/-- It is impossible for G F + M H to be strictly positive at each of
these ten corners. Equivalently the even test block has been divided by t. -/
theorem forbid {G M : ℝ[X]} (hG : G.natDegree ≤ 3) (hM : M.natDegree ≤ 4)
    (hp : ∀ i : Fin 10,
      0 < G.eval (s.t i) * (edge s.J false (choice false (s.d.cell i))).eval (s.t i) +
        M.eval (s.t i) * (edge s.J true (choice true (s.d.cell i))).eval (s.t i)) : False := by
  let P := evenAxis s.weak * M - (X * oddAxis s.weak) * G
  have hd : P.natDegree ≤ 8 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_mul_le ..).trans (Nat.add_le_add (evenAxis_degree_le s.R.ref.degree) hM)
    refine (natDegree_mul_le ..).trans ?_
    have ho : (oddAxis s.weak).natDegree ≤ 4 := oddAxis_degree_le s.R.ref.degree
    exact Nat.add_le_add ((natDegree_mul_le ..).trans (Nat.add_le_add natDegree_X.le ho)) hG
  have h (i : Fin 10) : 0 < (-1 : ℝ) ^ i.val * P.eval (s.t i) := by
    obtain ⟨_,_,_,he,ho⟩ := (s.R.support.row i).physical_data (s.R.inside (s.live i))
    have hh : 0 < (s.R.support.row i).height * P.eval (s.t i) := by
      have ht := hp i
      rw [← s.R.selected_axis (s.live i) false,← s.R.selected_axis (s.live i) true] at ht
      change 0 < G.eval (s.t i) * (evenAxis (s.R.support.row i).den).eval (s.t i) +
        M.eval (s.t i) * (oddAxis (s.R.support.row i).den).eval (s.t i) at ht
      dsimp only [t,Realization.t,P,weak] at ht ⊢
      rw [he,ho] at ht
      rw [eval_sub,eval_mul,eval_mul,eval_mul,eval_X]
      linarith only [ht]
    have hn := right_ne_zero_of_mul hh.ne'
    apply lt_of_le_of_ne _ (Ne.symm (mul_ne_zero (by simp) hn))
    simpa only [if_pos s.pos,one_mul] using sign_height s.R (s.live i) hh.le
  have hm : StrictMono (fun i : Fin 9 ↦ s.t i.succ) := fun _ _ hij ↦ s.mono
    (Fin.succ_lt_succ_iff.mpr hij)
  have hx : s.t 0 < s.t (0 : Fin 9).succ := s.mono (by decide)
  have hn : (-P).eval (s.t 0) < 0 := by
    rw [eval_neg,neg_neg_iff_pos]
    simpa using h 0
  apply hn.not_ge
  apply before_first hm hx (by rwa [natDegree_neg])
  intro i
  simpa only [eval_neg,mul_neg,Fin.val_succ,pow_succ,mul_one,neg_mul] using (h i.succ).le

end Sample

end
end SPR.N9.Limit

