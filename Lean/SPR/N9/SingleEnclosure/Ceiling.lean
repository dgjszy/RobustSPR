import SPR.N9.SingleEnclosure.Discount

/-!
# Simultaneous bounds at the true odd poles
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof

structure Third (l : Ceiling) (t : Layout) : Prop where
  rat : SingleRatio.ratio t ≤ val l.rat
  T : t.T ≤ val l.T
  Tu : val l.T ≤ 1
  k : t.κ ≤ val l.k
  N : t.N ≤ val l.N
  den : t.adjusted ≤ val l.den

variable {v : State} {t : Layout} {f : Early} {w : Fourth}

theorem third (u : Laws t) (a : Fits v t) (h : First f t) (b : Second w t) :
    Third (ceiling v f w) t := by
  have h₁ := all_range u a h b
  have h₂ := cut_range u a h b
  have hk := bound_k u a h b
  have he : val (boundT v f w) ≤ 1 := (left _ _).trans (top_one h)
  exact ⟨upper_lo h₁.rat h₂.rat,bound_T u a h b,he,hk,
    upper_lo (n_top u a h b) (t.nk.le.trans hk),
    addU unit.ge (upper_lo (supplement_le a h) (rate_le a h))⟩

theorem pass_ceiling {l : Ceiling} (a : Fits v t) (h : First f t) (c : Third l t) :
    passCeiling v f l = true := by
  rw [passCeiling,Bool.and_eq_true]
  exact ⟨strict (a.x.trans_lt t.XT) c.T,fit h.n c.N⟩

end SPR.N9.SingleEnclosure
end
