import SPR.N9.Bend.Four

/-!
# A sign for the gain from eight pins only, allowing both quartic widths
-/

namespace SPR.N9.Bend

noncomputable section


open SplitGain Normal

namespace Pair

variable (P : Pair)


open Polynomial

def weight (d : Bool) (i : Fin 5) := (P.L.D.W d).coeff i

theorem eval (d : Bool) (t : ℝ) : Layout.poly (P.weight d) t = (P.L.D.W d).eval t := by
  have hd : (P.L.D.W d).natDegree ≤ 4 := (natDegree_sub_le _ _).trans
    (max_le (P.L.ok.edge d true) (P.L.ok.edge d false))
  rw [eval_eq_sum_range' (show (P.L.D.W d).natDegree < 5 by omega)]
  exact Fin.sum_univ_eq_sum_range (fun i => (P.L.D.W d).coeff i * t ^ i) 5

theorem exclude (m : Pin P.L.D 7 false) (q : Pin P.L.D 7 true) : False := by
  obtain ⟨k,w,hk,hw,hb,hQ⟩ := P.factor m q
  let T : Layout :=
    ⟨P.L.a,P.b,P.L.r,P.L.c,P.L.s,P.L.u,P.L.v,P.L.d,P.L.h,P.L.j,P.L.l,m.t,q.t,P.L.z,k,w,
      P.L.rp,P.L.ra,P.ab,P.bc,P.L.cs,P.L.su,P.L.uv,P.L.vd,P.L.dh,P.L.hj,P.L.jl,
      P.lm m,P.mq m q,P.qz q,P.L.stepEq,P.threshold,hk,hw,hb⟩
  have h₁ (t) : P.L.K.eval t = T.sq t + T.xx t * Layout.poly (P.weight false) t := by
    rw [P.eval,P.k_read,hQ,P.L.weakX]
    rfl
  have h₂ (t) : T.sheet (P.weight false) (P.weight true) t = P.L.P.eval t := by
    rw [Layout.sheet,← h₁,P.eval,P.p_read,P.L.weakC]
    rfl
  apply T.impossible (P.weight false) (P.weight true)
    (fun i => P.L.ok.widths false i) (fun i => P.L.ok.widths true i)
  · rw [h₂]
    exact P.L.first.zero true false (by decide) (by decide)
  · rw [h₂]
    exact P.second.zero true false (by decide) (by decide)
  · intro t ht
    rw [h₂]
    exact (P.L.ok.sheet true false).nonneg t ht.le
  intro t ht
  rw [← h₁]
  exact (P.L.ok.sheet true true).nonneg t ht.le

end Pair

/-- The signs and two ordinary widths at 11, 33, 44 and 77 suffice. -/
theorem one_side {D : Data} (h : D.Valid) (a : Pin D 1 false) (b : Pin D 1 true)
    (u : Pin D 3 false) (v : Pin D 3 true) (f : Pin D 4 false) (g : Pin D 4 true)
    (m : Pin D 7 false) (q : Pin D 7 true) : gain D f.t g.t ≤ 0 := by
  by_contra! hg
  have hu := (a.right 2 (by decide) (by decide)).trans (u.left 2 (by decide) (by decide))
  obtain ⟨M,he,hm,_⟩ := Units.Change.choose h (sub_pos.mpr hu)
  refine Pair.exclude
    ⟨⟨M.move D,M.valid _ h,hm,M.pin a,M.pin u,M.pin v,M.pin f,M.pin g,?_,?_⟩,
      M.pin b⟩ (M.pin m) (M.pin q)
  · change u.t / M.h = a.t / M.h + 1
    have hh := M.hp
    field_simp
    linarith only [he]
  · rwa [same]


end
end SPR.N9.Bend

