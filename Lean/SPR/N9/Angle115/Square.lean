import SPR.N9.Angle115.Expand

/-!
# A single square for the two positive residues
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

/-- The two scalar reciprocal terms keep the same midpoint, even in the limit. -/
private theorem two_costs {x y m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    2*(x+y) ≤ x^2/m + y^2/n + (m+n) := by
  have hx : 2*x ≤ x^2/m + m := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hm]
    linarith only [sq_nonneg (x-m)]
  have hy : 2*y ≤ y^2/n + n := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hn]
    linarith only [sq_nonneg (y-n)]
  linarith only [hx,hy]

def penalty (o : ℝ) := D.debit o*(D.s+D.π-D.c-D.b)

def loads (o : ℝ) :=
  Real.sqrt (D.base o) + Real.sqrt ((1+D.debit o)*D.slack)

namespace Live
variable {D} (h : D.Live)
include h

theorem remnant {o : ℝ} (hp : 0 ≤ o) (ho : o < D.r) :
    D.base o/(D.b-o) + (1+D.debit o)*D.slack/(D.c-D.b) + D.penalty o < D.c-o := by
  have hk := h.grouped hp ho
  suffices he : D.slack/(D.c-D.b) + D.debit o*((D.s-D.b)*(D.π-D.b)/(D.c-D.b)) =
      (1+D.debit o)*D.slack/(D.c-D.b) + D.penalty o by linarith only [hk,he]
  have hb := sub_pos.mpr D.bc
  unfold slack penalty
  field_simp
  ring

theorem root_cap {o : ℝ} (hp : 0 ≤ o) (ho : o < D.r) :
    D.loads o + D.penalty o/2 < D.c-o := by
  have hr := two_costs (x := Real.sqrt (D.base o))
    (y := Real.sqrt ((1+D.debit o)*D.slack))
    (sub_pos.mpr (ho.trans (D.ra.trans D.ab'))) (sub_pos.mpr D.bc)
  rw [Real.sq_sqrt (D.short_base ho).le,Real.sq_sqrt (mul_pos
    (add_pos one_pos (D.debit_pos hp ho)) D.slack_pos).le] at hr
  unfold loads
  linarith only [hr,h.remnant hp ho]
end Live

end
end SPR.N9.Twelve.Frame
