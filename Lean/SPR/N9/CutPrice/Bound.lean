import SPR.N9.CutPrice.Poles

/-!
# A necessary comparison independent of the earlier pin

The quadratic term of the quartic can be bounded at the two ends of the
weak - root gap. Both pole terms have the same sign.
-/
namespace SPR.N9.CutPrice
noncomputable section
open Polynomial Set Filter Topology

variable {Y : ℝ[X]} {s u v c j A B : ℝ} {f : ℝ → ℝ}

def lower (A B c j s v : ℝ) :=
  A / (v - c) / (v - c) ^ 2 + B / (j - s) / (j - v) ^ 2

def cap (Z : ℝ[X]) (s v : ℝ) := max (bend Z s v) (bend Z v v)

theorem floor_le (hc : c < u) (hs : s < u) (hu : u < v) (hj : v < j)
    (ha : 0 ≤ A) (hb : 0 ≤ B) :
    lower A B c j s v ≤ charge A B c j u v := by
  unfold lower charge
  exact add_le_add
    (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left ha (sub_pos.mpr hc) (sub_le_sub_right hu.le _)) (sq_nonneg _))
    (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left hb (sub_pos.mpr (hu.trans hj)) (sub_le_sub_left hs.le _))
      (sq_nonneg _))

/-- The polynomial part must dominate even the smaller exterior charges. -/
theorem obstruction (hy : Y.natDegree ≤ 6) (hp : 0 ≤ Y.coeff 6)
    (hc : c < u) (hs : s < u) (hu : u < v) (hj : v < j)
    (ha : 0 ≤ Y.eval c) (hb : 0 ≤ Y.eval j)
    (he : ∀ᶠ t in 𝓝 v, f t = Y.eval t / SupportCut.base c j t)
    (hr : f u = Y.eval u / SupportCut.base c j u)
    (h : f u < f v - (v - u) * deriv f v) :
    lower (Y.eval c / (j - c)) (Y.eval j / (j - c)) c j s v <
      cap (body Y c j) s v := by
  have hd := size (n := 5) hy c
  have hz : (body Y c j).natDegree ≤ 4 := size (n := 4) hd j
  have hp4 : 0 ≤ (body Y c j).coeff 4 := by
    rw [body, height hd, height hy]
    exact hp
  have ha' := sub_pos.mpr ((hc.trans hu).trans hj)
  have hn := floor_le hc hs hu hj (div_nonneg ha ha'.le) (div_nonneg hb ha'.le)
  refine lt_of_le_of_lt hn (lt_of_lt_of_le ?_ (endpoint hp4 hs hu))
  apply sub_neg.mp
  apply neg_of_mul_neg_right _ (sq_nonneg (u - v))
  have ex : ∀ᶠ t in 𝓝 v,
      f t = (Y.eval c / (j - c)) / (t - c) + (Y.eval j / (j - c)) / (j - t) -
        (body Y c j).eval t := by
    filter_upwards [he, Ioo_mem_nhds (hc.trans hu) hj] with t ht hi
    exact ht.trans (exterior hi.1 hi.2)
  rw [← joint hz hc hu hj ex (hr.trans (exterior hc (hu.trans hj)))]
  linarith only [h]

end
end SPR.N9.CutPrice
