import SPR.N9.FreeBounds.Narrow

/-!
# Several views of the short contact lengths
-/

noncomputable section
namespace SPR.N9.FreeBounds
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)

structure Base (f : FreeCalc.Range) (t : FreeUnit.Chart) : Prop where
  m : val f.m ≤ t.m
  M : t.m ≤ val f.M
  Mu : val f.M ≤ 1
  t0 : val f.t ≤ t.T
  T : t.T ≤ val f.T
  Tu : val f.T ≤ 1
  e : val f.e ≤ t.E
  E : t.E ≤ val f.E
  w : val f.w ≤ t.w
  W : t.w ≤ val f.W
  Wu : val f.W ≤ 3 / 4
  r : val f.r ≤ t.K
  R : t.K ≤ val f.R

variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range}

theorem base (h : Fits v t) : Base (narrow v) t := by
  have he : val (narrow v).e ≤ t.E := (prod_lower (t_lower h) h.q).trans_eq t.TQ
  have hE : t.E ≤ val (narrow v).E :=
    t.TQ.symm.trans_le (prod_upper (t_upper h) h.Q t.Qp.le)
  have hh : t.K ≤ val (3 * scale / 2 - 2 * v.a) := by
    rw [Dyadic.sub,twice,show val (3 * scale / 2) = 3 / 2 by norm_num [val,scale]]
    exact le_max_of_le_right (by linarith only [t.height,t.a_eq,h.a])
  refine ⟨m_lower h,m_upper h,?_,t_lower h,t_upper h,?_,he,hE,
    prod_lower (t_lower h) (m_lower h),?_,?_,
    (prod_lower (m_lower h) he).trans_eq t.mE,
    upper_lo (t.mE.symm.trans_le (prod_upper (m_upper h) hE t.Ep.le)) hh⟩
  · exact (left _ _).trans ((left _ _).trans h.Mu)
  · exact (left _ _).trans ((left _ _).trans h.Tu)
  · exact upper_lo (by rw [three_eq]; linarith only [t.w_limit])
      (prod_upper (t_upper h) (m_upper h) t.mp.le)
  · exact (left _ _).trans three_eq.le

theorem a_ceiling (h : Fits v t) (u : Base (narrow v) t) : t.a < val (narrow v).A := by
  refine lo_strict (lo_strict h.A (t.head.trans_le u.W)) (lo_strict ?_ ?_)
  · have he := (prod_lower h.b u.e).trans_eq t.bE
    have ht : t.a < 1 - (t.ξ + t.β) := by linarith only [t.βξ,t.a_eq]
    exact ht.trans_le (diff_upper unit.ge (addL h.x he))
  · refine lt_of_lt_of_le ?_ (cutU 2 _ (by decide))
    rw [Dyadic.sub,show val (3 * scale / 2) = 3 / 2 by norm_num [val,scale]]
    norm_num only [Nat.cast_ofNat]
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact lt_max_of_lt_right (lt_of_lt_of_le
      (show t.a * 2 < 3 / 2 - t.K by linarith only [t.height,t.a_eq]) (sub_le_sub_left u.r _))


end SPR.N9.FreeBounds
end
