import SPR.N8.Triple.Harm
import SPR.N8.Triple.Real
import SPR.N8.Slope.Negative

/-!
# The actual forward word with three double zeros on each diagonal
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open Five General General.RadiusBound View

/-- Keep the orientation explicit for the complementary quartic case. -/
theorem physical {K : Box 8} {W : Witness K} {o : Bool}
    {t a b u v x y m p : Fin W.chart.rows}
    (h : Pattern W.chart W.left W.right o true t a u v x y m p)
    (hc : cell W.chart W.left W.right o b = 2)
    (hs : source W.chart W.left W.right o b = 3) :
    ∃ B : Data, Realized W o B ∧ ∃ A : Upper B, ∃ (I : Interp B) (P : Project I)
      (R : Coordinates P) (V : Window), Link R V ∧ B.L.m < 0 ∧
        TailPeak.Late B ∧ 0 < e B ∧ A.Λ < B.l := by
  have R : W.Regular := ⟨h.1,h.2.1⟩
  obtain ⟨B,hp,hr,ht⟩ := realize (W := W) R h
  have hl := TailPeak.late R h hp ht
  obtain ⟨A⟩ := upper R h hp hr hl hc hs
  obtain ⟨I⟩ := B.interp
  obtain ⟨P⟩ := I.projection
  obtain ⟨Z⟩ := P.coords
  let F : Slope.Axis B := ⟨I,P,Z⟩
  have hm := (F.negative hl).2
  obtain ⟨V,hv⟩ := window Z hl hm
  exact ⟨B,hr,A,I,P,Z,V,hv,hm,hl,hv.harm A⟩

theorem forward {K : Box 8} {W : Witness K} {t a b u v x y m p : Fin W.chart.rows}
    (h : Pattern W.chart W.left W.right false true t a u v x y m p)
    (hc : cell W.chart W.left W.right false b = 2)
    (hs : source W.chart W.left W.right false b = 3) : False := by
  obtain ⟨B,hr,_,_,_,_,_,_,_,_,he,_⟩ := physical (W := W) h hc hs
  have hd : B.E.natDegree ≤ 3 := by
    rw [hr.E]
    exact evenWidth_degree K
  unfold e at he
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 3 < 4)),mul_zero] at he
  exact lt_irrefl _ he

end
end SPR.N8.Triple
