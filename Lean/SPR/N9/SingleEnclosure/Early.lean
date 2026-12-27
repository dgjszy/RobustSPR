import SPR.N9.SingleEnclosure.Far
import SPR.N9.SingleEnclosure.Center
import SPR.N9.SingleEnclosure.Split

/-!
# First stage of the iteration
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale SingleCalc Dyadic WindowProof

structure First (f : Early) (t : Layout) : Prop where
  a : val f.a ≤ t.a
  A : t.a ≤ val f.A
  g : val f.g ≤ t.s
  G : t.s ≤ val f.G
  gu : 1 ≤ val f.g
  c : val f.c ≤ t.c
  C : t.c ≤ val f.C
  cp : 0 < val f.c
  Cu : val f.C ≤ 1
  I : t.I ≤ val f.I
  Iu : val f.I ≤ 1
  X : t.X ≤ val f.X
  Xu : val f.X ≤ 1
  Q : t.q ≤ val f.Q
  Qu : val f.Q ≤ 1 / 2
  b : val f.b ≤ t.b
  S : t.σ ≤ val f.S
  e : val f.e ≤ t.η
  n : val f.n ≤ t.N

variable {v : State} {t : Layout} {f : Early}

theorem G_bounds (r : Fits v t) :
    val (early v).a ≤ t.a ∧ t.a ≤ val (early v).A ∧
    val (early v).g ≤ t.s ∧ t.s ≤ val (early v).G ∧ 1 ≤ val (early v).g := by
  have ha : val (early v).a ≤ t.a := (prod_lower r.p r.e).trans_eq (p_mul t)
  have hb : t.a ≤ val (early v).A :=
    upper_lo (t.aw.le.trans unit.ge) ((p_mul t).symm.trans_le (prod_upper r.P r.E t.ep.le))
  refine ⟨ha,hb,?_,?_,?_⟩
  · have hh := addL unit.le (prod_lower r.u (diff_lower unit.le hb t.aw.le))
    rwa [o_mul,add_sub_cancel] at hh
  · have hh := addU unit.ge (prod_upper r.U (diff_upper unit.ge ha) (sub_pos.mpr t.aw).le)
    rwa [o_mul,add_sub_cancel] at hh
  change 1 ≤ val (scale+_)
  rw [sum,unit]
  exact le_add_of_nonneg_right (nn _)

theorem I_bound (h : Laws t) (r : Fits v t) (ha : val (early v).a ≤ t.a) :
    t.I ≤ val (early v).I := by
  have hp : 0 < val (scale + (early v).a) := by
    rw [sum,unit]
    exact add_pos_of_pos_of_nonneg one_pos (nn _)
  exact upper_lo r.I (div_one ((addL unit.le ha).trans h.volumes.lower.le) hp)

theorem X_bound (r : Fits v t) (hi : t.I ≤ val (early v).I)
    (hg : val (early v).g ≤ t.s) (hp : 1 ≤ val (early v).g) :
    t.X ≤ val (early v).X :=
  upper_lo (upper_lo r.X (t.XI.le.trans hi))
    (div_one (hg.trans t.sx.le) (positive_one hp))

theorem first (h : Laws t) (r : Fits v t) : First (early v) t := by
  obtain ⟨ha,hA,hg,hG,hp⟩ := G_bounds r
  have hi := I_bound h r ha
  have hx := X_bound r hi hg hp
  have hh : val (early v).I ≤ 1 := (left _ _).trans r.Iu
  have he := far h r.q hg
  refine ⟨ha,hA,hg,hG,hp,?_,big_c r hA,?_,?_,hi,hh,hx,?_,?_,?_,?_,?_,?_,?_⟩
  · exact lower_hi (half_unit.le.trans (half_c t h)) (small_c r ha)
  · exact (show 0 < val (scale / 2) by rw [half_unit]; norm_num).trans_le (hi_left _ _)
  · exact (Dyadic.le.mpr (Nat.sub_le _ _)).trans unit.le
  · exact (left _ _ |>.trans (right _ _)).trans hh
  · exact upper_lo r.Q (upper_q h hp hg (small_span r))
  · exact (left _ _).trans r.Qu
  · exact lower_hi (r.e.trans t.eb.le) (root_before h r.q hg).le
  · exact upper_lo r.S (guarded h.σ1.le ((mul_le_mul_of_nonneg_left
      (diff_lower unit.le r.E t.ew.le) t.sigp.le).trans he))
  · exact lower_hi r.e (SingleBill.inc_le t.ep.le
      ((mul_le_mul_of_nonneg_left r.s (sub_pos.mpr t.ew).le).trans
        ((mul_comm _ _).le.trans he)))
  exact (prod_lower r.x (diff_lower unit.le r.M t.M1.le)).trans_eq (N_eq t)

theorem pass_early (h : Laws t) (r : Fits v t) (a : First f t) :
    passEarly v f = true := by
  have hi : t.I * (1 + t.a) < 1 := by
    rw [Layout.I,one_div,mul_comm,← div_eq_mul_inv]
    exact (div_lt_one (one_pos.trans t.wi)).mpr h.volumes.lower
  have hn := t.nk.trans (t.kX.trans t.XI)
  have hx := (mul_comm t.X t.s).trans_lt (SingleRatio.at_X t)
  simp only [passEarly,Bool.and_eq_true]
  exact ⟨⟨below_one ((prod_lower r.x a.g).trans_lt hx),
    below_one ((prod_lower r.i (addL unit.le a.a)).trans_lt hi)⟩,
    strict (a.n.trans_lt hn) a.I⟩

end SPR.N9.SingleEnclosure
end
