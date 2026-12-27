import SPR.N9.Trident.Upper

/-!
# Moving all six factors to the first weak root
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Upper

variable {B : Data} (A : Upper B)


def weight (t : ℝ) := (A.b - t) ^ 2 * (B.m - t) ^ 2 * (B.p - t) ^ 2
def amount (B : Data) (f i n t : ℝ) :=
  (B.c - t) * (f - t) * (B.d - t) * (B.j - t) * (i - t) * (n - t)

theorem rw_pos : 0 < A.weight B.r := by
  have hr := B.ra.trans (B.ac.trans (B.cu.trans B.uv))
  have h₁ := sub_pos.mpr A.rb
  have h₂ := sub_pos.mpr (hr.trans B.vm)
  have h₃ := sub_pos.mpr (hr.trans (B.vm.trans B.mp))
  unfold weight
  positivity

theorem ow_pos : 0 < A.weight 0 := by
  have h₁ := B.rpos.trans A.rb
  have h₂ := B.vpos.trans B.vm
  have h₃ := B.ppos
  simp only [weight,sub_zero]
  positivity

theorem ratio {f i n : ℝ} (hr : B.r < f) (hb : f < A.b) (hu : B.u < i)
    (hv : i < B.v) (hm : B.m < n) (hp : n < B.p) :
    amount B f i n B.r * A.weight 0 ≤ amount B f i n 0 * A.weight B.r := by
  have lo {a d : ℝ} (ha : a < d) : (a - B.r) * d ≤ a * (d - B.r) := by
    linarith only [mul_lt_mul_of_pos_left ha B.rpos]
  have rv := B.ra.trans (B.ac.trans (B.cu.trans B.uv))
  have h₁ := sub_pos.mpr (B.ra.trans B.ac)
  have h₂ := sub_pos.mpr hr
  have h₃ := sub_pos.mpr (rv.trans B.vd)
  have h₄ := sub_pos.mpr (rv.trans B.vj)
  have h₅ := sub_pos.mpr (B.ra.trans (B.ac.trans (B.cu.trans hu)))
  have h₆ := sub_pos.mpr (rv.trans (B.vm.trans hm))
  have h₇ := B.rpos.trans A.rb
  have h₈ := B.vpos.trans B.vm
  have h₉ := B.ppos
  have hh :
      (B.c - B.r)*A.b*((f - B.r)*A.b)*((B.d - B.r)*B.m)*((B.j - B.r)*B.m)*
        ((i - B.r)*B.p)*((n - B.r)*B.p) ≤
      B.c*(A.b - B.r)*(f*(A.b - B.r))*(B.d*(B.m - B.r))*(B.j*(B.m - B.r))*
        (i*(B.p - B.r))*(n*(B.p - B.r)) := by
    have h₁₀ := sub_pos.mpr A.rb
    have h₁₁ := sub_pos.mpr (rv.trans B.vm)
    have h₁₂ := sub_pos.mpr (rv.trans (B.vm.trans B.mp))
    have h₁₃ := B.cpos
    have h₁₄ := B.rpos.trans hr
    have h₁₅ := B.dpos
    have h₁₆ := B.pj
    have h₁₇ := B.upos.trans hu
    have h₁₈ := h₈.trans hm
    gcongr ?_ * ?_ * ?_ * ?_ * ?_ * ?_
    all_goals first | positivity | apply lo
    all_goals first | exact A.cb | exact hb | exact B.dj.trans A.jm | exact A.jm |
      exact hv.trans (B.vm.trans B.mp) | exact hp
  unfold amount weight
  linarith only [hh]

end Upper

end
end SPR.N9.Trident

