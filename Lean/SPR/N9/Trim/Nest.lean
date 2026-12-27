import SPR.N9.Trim.First

/-!
# A fixed narrower failed translate remains inside every cut translate
-/
namespace SPR.N9.Trim
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

variable {K J : Box 9} {b f : ℝ[X]} {d : Pattern} {x c r : ℝ}

namespace Cut
variable (h : Cut K x)

/-- The full translated endpoint contains every earlier retained width at
positive powers. Only the constant term needs slack. -/
theorem encloses (hc : 0 ≤ c) (hr : r ≤ 1)
    (hx : x ≤ (1-r) * (width K false).eval c) (e : Bool) (k : ℕ) :
    (axisEnd K c r e true).coeff k ≤ (axisEnd h.thin c 1 e true).coeff k := by
  rw [upper_end,upper_end,h.low,h.length,map_sub,ite_self,C_1,one_mul,coeff_add,coeff_add,
    coeff_C_mul,coeff_sub]
  apply add_le_add le_rfl
  cases e
  · rw [if_neg Bool.false_ne_true,if_neg Bool.false_ne_true,taylor_C,coeff_C]
    split
    next he =>
      rw [he,coeff_zero_eq_eval_zero,taylor_eval,zero_add]
      linarith only [hx]
    rw [sub_zero]
    exact mul_le_of_le_one_left (width_shift hc _ _ _) hr
  simp

theorem nested (hc : 0 ≤ c) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hx : x ≤ (1-r) * (width K false).eval c)
    {a : ℝ[X]} (ha : (box K hc hr).Contains a) :
    (box h.thin hc zero_le_one).Contains a := by
  refine ⟨ha.1,ha.2.1,fun j ↦ ?_⟩
  obtain ⟨hl,hh⟩ := ha.2.2 j
  simp only [Transport.box,endpoint,Transport.read,Bool.not_false,Bool.not_true,lower_end,h.low] at hl hh ⊢
  split_ifs at hl hh ⊢ with hj
  · exact ⟨hl,hh.trans (h.encloses hc hu hx _ _)⟩
  exact ⟨(neg_le_neg (h.encloses hc hu hx _ _)).trans hl,hh⟩

end Cut

end
end SPR.N9.Trim
