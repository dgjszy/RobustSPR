import SPR.N9.PeakPlace.Box

/-!
# A positive interior peak even if further zeros are present
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

open Set Filter Topology
namespace Box
variable (B : Box)
def ref (t : ℝ) := B.W t*(B.l-t)

theorem wp {t : ℝ} (hj : B.j < t) : 0 < B.W t :=
  mul_pos (mul_pos (pow_pos (B.jp.trans hj) 4)
    (sub_pos.mpr (B.cd.trans (B.dj.trans hj)))) (sub_pos.mpr (B.dj.trans hj))

theorem ref_pos {t : ℝ} (hj : B.j < t) (hl : t < B.l) : 0 < B.ref t :=
  mul_pos (B.wp hj) (sub_pos.mpr hl)

theorem some_pos (H : B.Sheets) {u v : ℝ} (hj : B.j < u) (hu : u < v) :
    ∃ t ∈ Ioo u v, 0 < B.K t := by
  by_contra! h
  obtain ⟨p,hp,he⟩ := H.poly
  apply hp
  apply eq_of_infinite_eval_eq
  apply (Ioo_infinite hu).mono
  intro t ht
  show p.eval t = eval t 0
  rw [eval_zero,← he]
  exact le_antisymm (h t ht) (H.both t (B.jp.trans (hj.trans ht.1)))

theorem maximum (H : B.Sheets) :
    ∃ t, B.j < t ∧ t < B.l ∧ 0 < B.K t ∧ IsLocalMax (fun z => B.K z/B.ref z) t := by
  obtain ⟨u,v,hj,hu,hl,ha,hb⟩ := H.zeros
  obtain ⟨p,_,he⟩ := H.poly
  have hk : Continuous B.K := by rw [funext he]; exact p.continuous
  have hr (t : ℝ) (ht : t ∈ Icc u v) := B.ref_pos (hj.trans_le ht.1) (ht.2.trans_lt hl)
  have hc : ContinuousOn (fun z => B.K z/B.ref z) (Icc u v) :=
    hk.continuousOn.div (by unfold ref W; fun_prop) (fun x hx => (hr x hx).ne')
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu.le) hc
  obtain ⟨x,hx,hp⟩ := B.some_pos H hj hu
  have h := Ioo_subset_Icc_self hx
  have hv : 0 < B.K t/B.ref t := (div_pos hp (hr x h)).trans_le (hm h)
  have h1 : u < t := ht.1.lt_of_ne (by rintro rfl; simp [ha] at hv)
  have h2 : t < v := ht.2.lt_of_ne (by rintro rfl; simp [hb] at hv)
  refine ⟨t,hj.trans h1,h2.trans hl,(div_pos_iff_of_pos_right (hr _ ht)).mp hv,?_⟩
  filter_upwards [Ioo_mem_nhds h1 h2] with z hz
  exact hm (Ioo_subset_Icc_self hz)

end Box
end
end SPR.N9.PeakPlace
