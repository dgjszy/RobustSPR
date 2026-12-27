import SPR.N8.Grid33.Factors
import SPR.N8.Grid33.Strict

/-!
# The two negative and two positive windows of the odd numerator
-/

namespace SPR.N8.Grid33

noncomputable section

open Polynomial General General.RadiusBound Five

namespace Physical

variable {K : Box 8} {u : Shift.Run K} (T : Physical u)

theorem first : 0 < u.Q.eval T.ρ := by
  apply pos_of_mul_pos_left (strictOdd u (e := true) (v := false) T.rp T.f₁)
  rw [T.atMinus.2]
  have hk := T.re.trans (T.ei.trans T.ik)
  exact (mul_pos T.atMinus.1 (mul_pos (mul_pos (sub_pos.mpr T.re)
    (sub_pos.mpr hk)) (sub_pos.mpr (hk.trans T.kn)))).le

theorem oddNeg {e : Bool} {t : ℝ} (he : T.η < t) (hk : t < T.k)
    (ht : (u.E e).eval t = 0) : u.Q.eval t < 0 := by
  apply leftNeg (strictOdd u (v := false) (T.ep.trans he) ht)
  rw [T.atMinus.2]
  exact mul_neg_of_pos_of_neg T.atMinus.1 (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr he) (sub_pos.mpr hk))
    (sub_pos.mpr (hk.trans T.kn)))

theorem oddPos {e : Bool} {t : ℝ} (hk : T.k < t) (hn : t < T.n)
    (ht : (u.E e).eval t = 0) : 0 < u.Q.eval t := by
  apply pos_of_mul_pos_left (strictOdd u (v := false) (T.kp.trans hk) ht)
  rw [T.atMinus.2]
  exact (mul_pos T.atMinus.1 (mul_pos
    (mul_pos_of_neg_of_neg (sub_neg.mpr (T.ei.trans (T.ik.trans hk))) (sub_neg.mpr hk))
    (sub_pos.mpr hn))).le

theorem lastNeg : u.Q.eval T.δ < 0 := by
  apply leftNeg (strictOdd u (e := true) (v := false) T.dp T.f₄)
  rw [T.atMinus.2]
  have hn := T.nN.trans T.Nd
  have hk := T.kn.trans hn
  exact mul_neg_of_pos_of_neg T.atMinus.1 (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (sub_neg.mpr (T.ei.trans (T.ik.trans hk))) (sub_neg.mpr hk))
    (sub_neg.mpr hn))

theorem oddRoots :
    ∃ c d j, T.ρ < c ∧ c < T.π ∧ T.i < d ∧ d < T.Y ∧ T.γ < j ∧ j < T.δ ∧
      u.Q.eval c = 0 ∧ u.Q.eval d = 0 ∧ u.Q.eval j = 0 := by
  obtain ⟨c,rc,cp,hc⟩ := (oddForm u).down T.rπ T.first
    (T.oddNeg (e := true) (T.ex.trans T.xp) (T.pi.trans T.ik) T.f₂)
  obtain ⟨d,id,dy,hd⟩ := (oddForm u).root T.iY
    (T.oddNeg (e := false) T.ei T.ik T.e₂)
    (T.oddPos (e := false) T.kY (T.Yg.trans T.gn) T.e₃)
  obtain ⟨j,gj,jd,hj⟩ := (oddForm u).down T.gd
    (T.oddPos (e := true) (T.kY.trans T.Yg) T.gn T.f₃) T.lastNeg
  exact ⟨c,d,j,rc,cp,id,dy,gj,jd,hc,hd,hj⟩

end Physical

end
end SPR.N8.Grid33
