import SPR.N8.Tail56.Case
import SPR.N8.Five.Catalogue

/-!
# Removing 123344567 in the true reversed chart
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

open General View

/-- The exclusion uses the actual reflection of the ordinary cubic width. -/
theorem impossible {K : Box 8} {W : Witness K} {t a u v x y m p : Fin W.chart.rows}
    (h : Five.Pattern W.chart W.left W.right true false t a u v x y m p) : False := by
  have R : W.Regular := ⟨h.1,h.2.1⟩
  obtain ⟨B,hb,he,ht⟩ := Five.actual (W := W) R h
  have hz : B.E.coeff 0 = 0 := by
    rw [he,ev,if_pos rfl,coeff_reflect]
    exact coeff_eq_zero_of_natDegree_lt ((evenWidth_degree K).trans_lt (by decide : 3 < 4))
  apply exclude B hz ht
  rw [hb]
  have cm := h.2.2.2.2.2.2.2.2.2.2.2.1
  exact (R.compare true m 5).2.mpr (by rw [cm]; decide)

def negative := Stack.negative.filter (fun c => !(Five.test .negative c true false))

theorem lists : negative = [(2,7),(3,7)] ∧ Five.positive.length = 7 := by decide +kernel

theorem keep_negative {K : Box 8} (W : Witness K) (hn : W.chart = .negative)
    (hc : W.cuts ∈ Stack.negative) : W.cuts ∈ negative := by
  have he : Five.test W.chart W.cuts true false = false := by
    apply decide_eq_false
    exact fun h => impossible (W := W) h
  rw [hn] at he
  exact List.mem_filter.mpr ⟨hc,by simp [he]⟩

end
end SPR.N8.Tail56
