import Mathlib.Tactic

/-!
# Moving a decrease across a pair of poles by one exact difference
-/

namespace SPR.N9.Fall

noncomputable section


/-- A rational function with two positive residues followed by one negative residue. -/
structure Cubic where
  e : ℝ
  c : ℝ
  u : ℝ
  v : ℝ
  d : ℝ
  ep : 0 < e
  ec : e < c
  cu : c < u
  uv : u < v
  vd : v < d

namespace Cubic

variable (A : Cubic)

theorem eu : A.e < A.u := A.ec.trans A.cu
theorem ev : A.e < A.v := A.eu.trans A.uv
theorem cv : A.c < A.v := A.cu.trans A.uv
theorem up : 0 < A.u := A.ep.trans A.eu
theorem vp : 0 < A.v := A.ep.trans A.ev

def P (t : ℝ) := t*(t-A.c)*(t-A.d)
def value (t : ℝ) := A.P t / ((t-A.v)*(t-A.u)*(t-A.e))
def front := A.P A.e / ((A.v-A.e)*(A.u-A.e))
def mid := -A.P A.u / ((A.u-A.e)*(A.v-A.u))
def back := -A.P A.v / ((A.v-A.e)*(A.v-A.u))

theorem front_pos : 0 < A.front :=
  div_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg A.ep (sub_neg.mpr A.ec))
    (sub_neg.mpr (A.ev.trans A.vd))) (mul_pos (sub_pos.mpr A.ev) (sub_pos.mpr A.eu))

theorem mid_pos : 0 < A.mid :=
  div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos A.up (sub_pos.mpr A.cu))
    (sub_neg.mpr (A.uv.trans A.vd)))) (mul_pos (sub_pos.mpr A.eu) (sub_pos.mpr A.uv))

theorem expand {x : ℝ} (h : A.v < x) :
    A.value x = 1 + A.front/(x-A.e) + A.mid/(x-A.u) - A.back/(x-A.v) := by
  have h₀ := sub_pos.mpr A.eu
  have h₁ := sub_pos.mpr A.ev
  have h₂ := sub_pos.mpr A.uv
  have he := sub_pos.mpr (A.ev.trans h)
  have hu := sub_pos.mpr (A.uv.trans h)
  have hv := sub_pos.mpr h
  unfold value front mid back
  field_simp
  unfold P
  ring

theorem value_pos {x : ℝ} (h : A.d < x) : 0 < A.value x := by
  have hv := A.vd.trans h
  exact div_pos (mul_pos (mul_pos (A.vp.trans hv)
    (sub_pos.mpr (A.cv.trans hv))) (sub_pos.mpr h))
    (mul_pos (mul_pos (sub_pos.mpr hv) (sub_pos.mpr (A.uv.trans hv)))
      (sub_pos.mpr (A.ev.trans hv)))

end Cubic

end
end SPR.N9.Fall

