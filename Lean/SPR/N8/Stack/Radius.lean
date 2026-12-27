import SPR.N8.Stack.Model

/-!
# The far contact forces a lower radius at the third weak even root
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

open Fourth Filter Topology

theorem at_last :
    B.L.rate B.w + B.R.rate B.w + 2 * (1 / (B.w - A.v)) + 2 * (1 / (B.w - A.u)) =
      1 / (B.w - A.r) + 1 / (B.w - A.s) + 1 / (B.w - A.h) + 1 /
        (B.w - A.l) + Middle.slope B.E B.w := by
  have he : Rate B.w (fun z => B.E.eval z) (Middle.slope B.E B.w) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ (B.ew.pos _ B.wp).ne']
    exact B.E.hasDerivAt _
  have hs := A.sx.trans B.xw
  have ht := ((Rate.constant B.p).mul ((((Rate.linear (A.rs.trans hs).ne').mul
    (Rate.linear hs.ne')).mul (Rate.linear B.hw.ne')).mul (Rate.linear B.wl.ne))).mul he
  have hm : IsLocalMin (fun t => A.S.eval t+B.p*four A.toLayout t*B.E.eval t) B.w := by
    filter_upwards [lt_mem_nhds B.wp] with t hp
    rw [B.sw]
    exact B.right _ hp
  have h := (B.rate B.vw B.swp).equal ht hm B.sw B.swp
  linear_combination h

theorem paid_far : B.R.rate B.w < 1 / (B.w - A.h) := by
  have hp := (B.both B.wp B.swp).1
  have hv := A.up.trans A.uv
  have hw := B.wp
  have ht := sub_pos.mpr B.vw
  have hu := sub_pos.mpr (A.uv.trans B.vw)
  have h₁ := one_div_le_one_div_of_le hu (sub_le_sub_left (A.rs.trans A.su).le B.w)
  have h₂ := one_div_le_one_div_of_le hu (sub_le_sub_left A.su.le B.w)
  have h₃ : 4/B.w ≤ 2/(B.w+A.v)+2*(1/(B.w-A.v)) := by
    have hs := add_pos hw hv
    field_simp
    linarith only [sq_nonneg A.v]
  have h₄ : 1/(B.w-A.l) < 0 := div_neg_of_pos_of_neg one_pos (sub_neg.mpr B.wl)
  linarith only [h₁,h₂,h₃,h₄,B.slope_cap,B.at_last,B.far_rate B.hm B.vw hp]

theorem radius : (B.w - A.h) ^ 2 < B.R.val A.h := by
  have h := B.paid_far
  rw [Pair.rate,div_lt_div_iff₀ (B.both B.wp B.swp).2 (sub_pos.mpr B.hw)] at h
  linarith only [h,B.R.delta A.h B.w]

end Model

end
end SPR.N8.Stack
