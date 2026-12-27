import SPR.N9.PolarGap.Width

/-!
# The five-site gap theorem

A quartic remainder at two late sites and three earlier contacts
force the geometric mean of the late distances above the middle gap.
No hypothesis involves the leading coefficient of the width.
-/
namespace SPR.N9.PolarGap
noncomputable section
open Polynomial Filter Topology Set

variable {W J : ℝ[X]} {a b c d m j p q t : ℝ}

def difference (J W : ℝ[X]) (c d j p q t : ℝ) :=
  ((t-p)*(t-q))^2 * J.eval t + cross c d t * (t-j) * W.eval t

theorem charge (hp : p < q) (ht : t < p) :
    difference J W c d j p q t =
      ((t-p)*(t-q))^2 * (J.eval t - cross c d t * (bill W j p q).v t) := by
  have h₁ := sub_pos.mpr ht
  have h₂ := sub_pos.mpr (ht.trans hp)
  simp only [difference,bill,cost,Jet.times,Jet.double,Jet.fall,Jet.inv,poly]
  field_simp
  ring

theorem supports (hp : p < q) (ht : 0 < t) (htp : t < p)
    (h : ∀ x, 0 ≤ x → 0 ≤ difference J W c d j p q x)
    (e : difference J W c d j p q t = 0) : Support J c d (bill W j p q).v t := by
  have hu (z : ℝ) (hz : z < p) : 0 < ((z-p)*(z-q))^2 :=
    sq_pos_of_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hz) (sub_neg.mpr (hz.trans hp)))
  rw [charge hp htp] at e
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (hu t htp).ne'),?_⟩
  filter_upwards [lt_mem_nhds ht,gt_mem_nhds htp] with z hz hzp
  have w := h z hz.le
  rw [charge hp hzp] at w
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right w (hu z hzp))

/-- The strict gap is valid also on the equality face of the old bound. -/
theorem distance (ha : 0 < a) (hab : a < b) (hb : b < c) (hc : c < d) (hd : d < m)
    (hm : m < j) (hj : j < p) (hp : p < q) (hw : ∀ i, 0 ≤ W.coeff i)
    (hw' : ∀ t, 0 < t → 0 < W.eval t) (hu : J.natDegree ≤ 4)
    (h : ∀ x, 0 ≤ x → 0 ≤ difference J W c d j p q x)
    (ea : difference J W c d j p q a = 0) (eb : difference J W c d j p q b = 0)
    (em : difference J W c d j p q m = 0) :
    (j - m) ^ 2 < (p - j) * (q - j) := by
  by_contra! hs
  have hbm := (hb.trans hc).trans hd
  have hmp := hm.trans hj
  have hbp := hbm.trans hmp
  exact obstruction hab hb hc hd hu (bends ha hm hj hp hw hw' hs)
    (supports hp ha (hab.trans hbp) h ea) (supports hp (ha.trans hab) hbp h eb)
    (supports hp ((ha.trans hab).trans hbm) hmp h em)

end
end SPR.N9.PolarGap
