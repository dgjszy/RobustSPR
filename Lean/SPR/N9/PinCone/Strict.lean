import SPR.N9.PinCone.Cone

/-!
# A single pole makes every Newton remainder strictly positive

One positive term in the new numerator at each step is the full old
value at that node. No lower bound on the spacing is required.
-/
namespace SPR.N9.PinCone
open Set
noncomputable section

def Strong (s p : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ u, Cone s p u ∧ ∀ t ∈ Ioo s p, 0 < u t ∧ f t = u t / (p-t)

variable {s p z : ℝ} {f : ℝ → ℝ}

theorem Strong.pos (h : Strong s p f) (hz : z ∈ Ioo s p) : 0 < f z := by
  obtain ⟨u,_,e⟩ := h
  rw [(e z hz).2]
  exact div_pos (e z hz).1 (sub_pos.mpr hz.2)

theorem Strong.cont (h : Strong s p f) : ContinuousOn f (Ioo s p) := by
  obtain ⟨u,hu,e⟩ := h
  have hd : ContinuousOn (fun t => u t/(p-t)) (Ioo s p) :=
    hu.cont.div (continuousOn_const.sub continuousOn_id) (fun _ ht => (sub_pos.mpr ht.2).ne')
  exact hd.congr (fun t ht => (e t ht).2)

theorem Strong.step (h : Strong s p f) (hz : z ∈ Ioo s p) :
    ∃ g, Strong s p g ∧ Step s p z f g := by
  have hp := h.pos hz
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨v,hv,hv'⟩ := hu.step hz
  refine ⟨fun t => (v t+f z)/(p-t),
    ⟨_,hv.add (.constant (f z) hp.le),fun t ht => ⟨add_pos_of_nonneg_of_pos (hv.nn ht) hp,rfl⟩⟩,?_⟩
  intro t ht
  dsimp only
  rw [(e t ht).2,hv' t ht,(e z hz).2]
  have ha := sub_pos.mpr ht.2
  have hb := sub_pos.mpr hz.2
  field_simp
  ring

theorem Strong.strict (h : Strong s p f) : StrictMonoOn f (Ioo s p) := by
  intro a ha b hb hab
  obtain ⟨g,hg,e⟩ := h.step ha
  rw [e b hb]
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hab) (hg.pos hb))

end
end SPR.N9.PinCone
