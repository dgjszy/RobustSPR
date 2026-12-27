import SPR.N8.Stack.Crest

/-!
# The quartic constraints with both true even endpoints
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open General General.RadiusBound Middle Chord View Central

variable {K : Box 8} {W : Witness K} {o : Bool} {a b u v x y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v x y)

theorem true_peak : crest (place W R h) (W.band o 4 true) ∧
    peak (place W R h) (W.band o 4 true) := by
  let A := place W R h
  let p := W.band o 2 true
  let γ := W.band o 4 true
  have hp : p < A.u := by
    obtain ⟨_,_,_,_,_,_,_,_,cb,_,_,_,_,_,sb,_⟩ := h
    have ht := W.band_cmp o b 2
    dsimp only at ht
    rw [cb,sb] at ht
    exact lt_trans (show p < A.b from ht.1.mpr (by decide)) A.bu
  have hk : A.k < γ := W.band_lt o (by decide)
  have hn : γ < A.n := W.band_lt o (by decide)
  let F := E K o false
  let E₀ := ev o (evenWidth K)
  have hf : 0 < F.eval 0 := E_zero W.stable o false
  have hF : F ≠ 0 := by intro he; simp [he] at hf
  have he (t : ℝ) : F.leadingCoeff*TrueCuts.value A t+E₀.eval t = (E K o true).eval t := by
    have hv : F.leadingCoeff*TrueCuts.value A t = F.eval t := by
      rw [(W.even_four o false).factor hF]
      simp only [TrueCuts.value,A,place,F,mul_assoc]
    rw [hv,show E₀ = E K o true - F from (even_gap K o).symm,eval_sub]
    ring
  have H : TrueCuts.Cuts A p γ := by
    refine TrueCuts.of_width (W.band_pos _ _ _) hp hk hn
      ((W.even_four o false).top hf A.αp).1 (W.even_width o) ?_ ?_ ?_
    · rw [he]
      exact (W.even_four _ _).second
    · rw [he]
      exact (W.even_four _ _).third
    · intro t ht hi
      rw [he]
      exact W.even_middle o true (hp.trans_le ht) (hi.trans (A.iv.trans
        (A.vx.trans (A.xk.trans hk))))
  exact ⟨H.crest_bound,H.peak_bound⟩

end
end SPR.N8.Stack
