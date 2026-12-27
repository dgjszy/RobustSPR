import SPR.N9.PolarGap.Remove

/-!
# Three contacts of a quartic across a quadratic multiplier
-/
namespace SPR.N9.PolarGap
noncomputable section
open Polynomial Set Filter Topology

variable {J I : ℝ[X]} {a b c d m t : ℝ} {f g : ℝ → ℝ}

theorem Support.transfer (H : Support J c d f t) (ht : a < t)
    (e : ∀ z, J.eval z = cross c d z * line a f g z + (z - a) ^ 2 * I.eval z) :
    Support I c d (rest a f g) t := by
  have key (z : ℝ) (hz : a < z) :
      (z-a)^2*(I.eval z-cross c d z*rest a f g z) = J.eval z - cross c d z*f z := by
    have h := sub_pos.mpr hz
    rw [e,rest]
    field_simp
    ring
  constructor
  · have u := key t ht
    rw [H.equal,sub_self] at u
    exact sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_left (sq_pos_of_pos (sub_pos.mpr ht)).ne')
  filter_upwards [H.near,lt_mem_nhds ht] with z h hz
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (sub_pos.mpr hz))
  rw [key z hz]
  exact sub_nonneg.mpr h

/-- No quartic can support a function with positive anchored slopes at
these three sites after multiplication by the crossing quadratic. -/
theorem obstruction (hab : a < b) (hb : b < c) (hc : c < d) (hd : d < m)
    (hj : J.natDegree ≤ 4) (hr : Bending a m f g)
    (u : Support J c d f a) (v : Support J c d f b) (w : Support J c d f m) : False := by
  have hbm := (hb.trans hc).trans hd
  have ham := hab.trans hbm
  obtain ⟨I,hi,e⟩ := strip hj (u.hit (hr.step a ⟨le_rfl,ham.le⟩))
  exact no_pair hab hb hc hd hi hr
    ((v.transfer hab e).hit (grow hab (hr.step b ⟨hab.le,hbm.le⟩)))
    ((w.transfer ham e).hit (grow ham (hr.step m ⟨ham.le,le_rfl⟩)))

end
end SPR.N9.PolarGap
