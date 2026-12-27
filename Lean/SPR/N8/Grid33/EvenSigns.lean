import SPR.N8.Grid33.Factors
import SPR.N8.Grid33.Strict

/-!
# Three sign changes of the weak even axis before the last odd root
-/

namespace SPR.N8.Grid33

noncomputable section

open Polynomial General General.RadiusBound Five

namespace Physical

variable {K : Box 8} {u : Shift.Run K} (T : Physical u)

theorem early {v : Bool} {t : ℝ} (hp : 0 < t) (hi : t < T.i)
    (ht : (u.H v).eval t = 0) : u.P.eval t < 0 := by
  apply leftNeg (strictEven u (e := false) hp ht)
  change u.A.eval t < 0
  rw [T.atLower]
  have h := sub_pos.mpr hi
  have ha := sub_pos.mpr (hi.trans T.iY)
  have hb := sub_pos.mpr (hi.trans (T.iY.trans T.YO))
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (neg_neg_of_pos hp) h) ha) hb

theorem middle {v : Bool} {t : ℝ} (hi : T.i < t) (hy : t < T.Y)
    (ht : (u.H v).eval t = 0) : 0 < u.P.eval t := by
  have hp := T.ip.trans hi
  apply pos_of_mul_pos_left (strictEven u (e := false) hp ht)
  change 0 ≤ u.A.eval t
  rw [T.atLower]
  exact (mul_pos (mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hp) (sub_neg.mpr hi))
    (sub_pos.mpr hy)) (sub_pos.mpr (hy.trans T.YO))).le

theorem late {v : Bool} {t : ℝ} (hy : T.Y < t) (ho : t < T.O)
    (ht : (u.H v).eval t = 0) : u.P.eval t < 0 := by
  have hp := T.Yp.trans hy
  apply leftNeg (strictEven u (e := false) hp ht)
  change u.A.eval t < 0
  rw [T.atLower]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (neg_neg_of_pos hp) (sub_neg.mpr (T.iY.trans hy)))
    (sub_neg.mpr hy)) (sub_pos.mpr ho)

theorem evenRoots (hc : pair u.cuts) :
    ∃ r s h l, 0 < r ∧ r < T.η ∧ T.ξ < s ∧ s < T.A ∧ T.k < h ∧ h < T.n ∧ T.N < l ∧
      u.P.eval r = 0 ∧ u.P.eval s = 0 ∧ u.P.eval h = 0 ∧ u.P.eval l = 0 := by
  obtain ⟨h₀,h₄⟩ := ends hc
  obtain ⟨r,rp,re,hr⟩ := (evenForm u).down T.ep h₀ (T.early T.ep T.ei T.h₁)
  obtain ⟨s,xs,sa,hs⟩ := (evenForm u).root (T.xi.trans T.iA)
    (T.early T.xip T.xi T.g₁) (T.middle T.iA (T.Ak.trans T.kY) T.g₂)
  obtain ⟨h,kh,hn,hh⟩ := (evenForm u).down T.kn (T.middle T.ik T.kY T.h₂)
    (T.late (T.Yg.trans T.gn) (T.nN.trans (T.Nd.trans T.dO)) T.h₃)
  obtain ⟨l,nl,hl⟩ := last (evenForm u) h₄ hr hs hh (T.late T.YN (T.Nd.trans T.dO) T.g₃)
    (re.trans (T.ex.trans xs)) (sa.trans (T.Ak.trans kh)) (hn.trans T.nN)
  exact ⟨r,s,h,l,rp,re,xs,sa,kh,hn,nl,hr,hs,hh,hl⟩

end Physical

end
end SPR.N8.Grid33
