import SPR.N8.Stack.Curve

/-!
# The two true quartic constraints on the far lower even root
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central
namespace TrueCuts.Cuts

variable {A : Central.Layout} {p γ : ℝ} (H : Cuts A p γ)

include H

theorem at_root :
    2 * (A.i - A.u) * (A.k - A.u) + (max 0 (A.i - A.u - (γ - A.k)))
      ^ 2 < (A.n - A.k) * (A.n - A.i) := by
  let b := A.i-A.u
  let g := γ-A.k
  let z := A.n-A.k
  let h := A.k-A.i
  let r := A.i-A.α
  let a := A.u-p
  have hb := sub_pos.mpr A.ui
  have hg := sub_pos.mpr H.kg
  have hh := sub_pos.mpr (A.iv.trans (A.vx.trans A.xk))
  have hz := sub_lt_sub_right H.gn A.k
  have ht : 2*b*(b+h)+(max 0 (b-g))^2 < z*(z+h) := by
    rcases le_or_gt r z with hr|hr
    · apply direct (sub_pos.mpr H.up) hb hg hh hz hr
      have he := H.sec
      unfold chord f
      unfold value at he
      dsimp only [b,g,h,z,r,a]
      convert he using 1 <;> ring
    · apply other hb hg hh hz hr
      intro c hc hc'
      have hv := H.all (A.i-c) (by linarith only [hc']) (sub_lt_self _ hc)
      unfold value at hv
      unfold level
      dsimp only [b,g,h,z,r]
      linarith only [hv]
  unfold b g z h at ht
  rw [show A.i-A.u+(A.k-A.i) = A.k-A.u by ring,
    show A.n-A.k+(A.k-A.i) = A.n-A.i by ring] at ht
  exact ht

theorem crest_bound : crest A γ := by
  unfold crest
  have hh := H.at_root
  refine lt_of_le_of_lt ?_ (hh.trans_le ?_)
  · gcongr
    all_goals linarith only [A.xk,A.ui]
  · exact mul_le_mul_of_nonneg_right (sub_le_sub_left A.xk.le _)
      (sub_pos.mpr (A.iv.trans (A.vx.trans (A.xy.trans A.yn)))).le

theorem peak_bound : peak A γ := by
  intro t hu hi
  have hv := H.all t hu.le hi
  have ht := hi.trans (A.iv.trans A.vx)
  have hg := A.xk.trans H.kg
  have ha := A.αc.trans (A.ca.trans A.au)
  have he : (t-A.u)*(γ-A.α) < (t-A.α)*(γ-A.u) := by
    linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr (ht.trans hg))]
  have hx := sub_pos.mpr (ha.trans (hu.trans (ht.trans hg)))
  have hn := sub_pos.mpr (ht.trans (hg.trans H.gn))
  have hc := sub_pos.mpr (hu.trans (ht.trans hg))
  apply lt_of_mul_lt_mul_left _ hx.le
  calc
    _ ≤ (t-A.α)*(γ-A.u)*(A.i-t)*(A.k-t)*(A.n-t) := by
      rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_comm (γ-A.α)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right he.le (sub_pos.mpr hi).le)
        (sub_le_sub_right A.xk.le _) (sub_pos.mpr ht).le
        (mul_pos (mul_pos (sub_pos.mpr (ha.trans hu)) hc) (sub_pos.mpr hi)).le) hn.le
    _ < (γ-A.α)*((γ-A.k)*(γ-A.u)*(γ-A.i)*(A.n-γ)) := by
      unfold value at hv
      linarith only [mul_lt_mul_of_pos_right hv hc]
    _ ≤ _ := by
      have h₁ := sub_pos.mpr H.gn
      have h₂ := sub_pos.mpr ((A.iv.trans A.vx).trans hg)
      gcongr
      exact A.xk.le

end TrueCuts.Cuts

end
end SPR.N8.Stack
