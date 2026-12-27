import SPR.N8.QuarticCost.First
import SPR.N8.QuarticCost.Second
import SPR.N8.QuarticCost.Supply
import SPR.N8.Triple.Catalogue

/-!
# Elimination of 113344567 by the reflected upper corner
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open General View Triple Physical

theorem reverse {K : Box 8} {W : Witness K} {t a b u v x y m p : Fin W.chart.rows}
    (h : Five.Pattern W.chart W.left W.right true true t a u v x y m p)
    (hc : cell W.chart W.left W.right true b = 2)
    (hs : source W.chart W.left W.right true b = 3) : False := by
  obtain ⟨B,_,A,I,P,R,V,U,hm,_,_,hh⟩ := physical (W := W) h hc hs
  obtain ⟨Q⟩ := supply V (thresholdZ U A hh) (cap U hm) (cap' U hm)
  rcases le_or_gt (2*V.J) V.O with ho|ho
  · exact excludeO U A hh Q ho
  · exact excludeK U A hh Q ho

def negative := Tail56.negative.filter (fun c => !(Triple.test .negative c true))

theorem lists : negative = [(3,7)] ∧ Triple.directList.length = 5 := by decide +kernel

theorem keep_negative {K : Box 8} (W : Witness K) (hn : W.chart = .negative)
    (hc : W.cuts ∈ Tail56.negative) : W.cuts ∈ negative := by
  have he : Triple.test W.chart W.cuts true = false := by
    apply decide_eq_false
    rintro ⟨h,hc,hs⟩
    exact reverse (W := W) h hc hs
  rw [hn] at he
  exact List.mem_filter.mpr ⟨hc,by simp [he]⟩

end
end SPR.N8.QuarticCost
