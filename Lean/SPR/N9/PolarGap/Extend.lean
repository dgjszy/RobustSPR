import SPR.N9.PolarGap.Late
import SPR.N9.PolarGap.Bound

/-!
# The larger guaranteed radius for long intervals
-/
namespace SPR.N9.PolarGap
noncomputable section
open Polynomial Set

variable {W J : ℝ[X]} {a b c d m j p q R : ℝ}

theorem longer (ha : 0 < a) (hm : m < j) (hj : j < p) (hp : p < q)
    (hw : ∀ i, 0 ≤ W.coeff i) (hw' : ∀ t, 0 < t → 0 < W.eval t)
    (hr : 0 < R) (h₃ : 3 * R ≤ j - a)
    (h₄ : R * (j - a + (j - m)) ≤ (j - m) * (3 * (j - a) - 5 * (j - m)))
    (hu : (p - j) * (q - j) ≤ R ^ 2) :
    Bending a m (bill W j p q).v (bill W j p q).d := by
  constructor
  · intro z hz
    have h := hz.2.trans_lt (hm.trans hj)
    exact ((poly_at W z).times (cost_at h (h.trans hp))).first
  intro z hz
  rcases le_total R (j-z) with hs|hs
  · have h := hu.trans (pow_le_pow_left₀ hr.le hs 2)
    exact (bends ha (hz.2.trans_lt hm) hj hp hw hw' h).pos z ⟨hz.1,le_rfl⟩
  have h := hu.trans (pow_le_pow_left₀ hr.le (show R ≤ j-a by linarith only [hr,h₃]) 2)
  exact pay_width ha hz.1 (hz.2.trans_lt hm) hj hp hw hw' h
    (pay (payable hz.1 hz.2 hm hj hp hs h₃ h₄ hu))

theorem enlarged (ha : 0 < a) (hab : a < b) (hb : b < c) (hc : c < d) (hd : d < m)
    (hm : m < j) (hj : j < p) (hp : p < q) (hw : ∀ i, 0 ≤ W.coeff i)
    (hw' : ∀ t, 0 < t → 0 < W.eval t) (hu : J.natDegree ≤ 4)
    (h : ∀ x, 0 ≤ x → 0 ≤ difference J W c d j p q x)
    (ea : difference J W c d j p q a = 0) (eb : difference J W c d j p q b = 0)
    (em : difference J W c d j p q m = 0)
    (hr : 0 < R) (h₃ : 3 * R ≤ j - a)
    (h₄ : R * (j - a + (j - m)) ≤ (j - m) * (3 * (j - a) - 5 * (j - m))) :
    R ^ 2 < (p - j) * (q - j) := by
  by_contra! hs
  have hbm := (hb.trans hc).trans hd
  have hmp := hm.trans hj
  have hbp := hbm.trans hmp
  exact obstruction hab hb hc hd hu (longer ha hm hj hp hw hw' hr h₃ h₄ hs)
    (supports hp ha (hab.trans hbp) h ea) (supports hp (ha.trans hab) hbp h eb)
    (supports hp ((ha.trans hab).trans hbm) hmp h em)


/-- The two radii use the same three sites and the same two poles. -/
def Gaps (a m j p q : ℝ) : Prop :=
  (j - m) ^ 2 < (p - j) * (q - j) ∧
  ∀ R : ℝ, 0 < R → 3 * R ≤ j - a →
    R * (j - a + (j - m)) ≤ (j - m) * (3 * (j - a) - 5 * (j - m)) →
    R ^ 2 < (p - j) * (q - j)

theorem both (ha : 0 < a) (hab : a < b) (hb : b < c) (hc : c < d) (hd : d < m)
    (hm : m < j) (hj : j < p) (hp : p < q) (hw : ∀ i, 0 ≤ W.coeff i)
    (hw' : ∀ t, 0 < t → 0 < W.eval t) (hu : J.natDegree ≤ 4)
    (h : ∀ x, 0 ≤ x → 0 ≤ difference J W c d j p q x)
    (ea : difference J W c d j p q a = 0) (eb : difference J W c d j p q b = 0)
    (em : difference J W c d j p q m = 0)
    : Gaps a m j p q := by
  exact ⟨distance ha hab hb hc hd hm hj hp hw hw' hu h ea eb em,
    fun _ => enlarged ha hab hb hc hd hm hj hp hw hw' hu h ea eb em⟩

end
end SPR.N9.PolarGap
