import SPR.N8.Window445.Strong
import SPR.N8.Lower445.Shift
import SPR.N8.Projection445.Floor

/-!
# A single strict error allowance for every window test
-/

namespace SPR.N8.Window445

noncomputable section

open Scale44 Shared44 Projection445


/-- The origin comparison allows any larger integer here. -/
def count : ℝ := 100000000

/-- Retained fraction of the first-root distance from the origin. -/
def ε := (count-1)/count

theorem εp : 0 < ε := by norm_num [ε,count]
theorem ε1 : ε < 1 := by norm_num [ε,count]

open Lower445

variable {B : Reading} (H : Origin B count)

include H

theorem near : ε * B.profile.r ≤ B.ρ := by
  rw [ε,div_mul_eq_mul_div,div_le_iff₀ (show 0 < count by norm_num [count]), mul_comm B.ρ]
  exact (B.origin_shift H).le

theorem retained : ε ≤ B.profile.scale := by
  rw [Projection445.Profile.scale, le_div_iff₀ B.profile.G.pp, B.profile.base,
    ← mul_div_assoc, div_le_iff₀ B.profile.G.sp]
  apply le_trans (near H)
  have he : B.profile.r = B.G.s-1 := rfl
  change _ ≤ (1-B.G.Δ)*B.G.s
  have hu := B.ρlt
  rw [he] at hu
  linarith only [B.delta, mul_le_mul_of_nonneg_left (show 1+B.ρ ≤ B.G.s by
    linarith only [hu]) (sub_pos.mpr B.G.D1).le]

theorem uniform {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ε*(1-(1-B.G.Δ)*x) ≤ 1-B.G.p*x := by
  have hs := B.G.sp
  have hd : ε*B.G.Δ ≤ 1/B.G.s := by
    rw [le_div_iff₀ hs, mul_assoc]
    apply le_of_mul_le_mul_right _ (add_pos zero_lt_one B.ρpos)
    have hu := near H
    change ε*(B.G.s-1) ≤ _ at hu
    rw [mul_assoc, mul_right_comm B.G.Δ,B.delta]
    linarith only [hu,ε1]
  rw [Geometry.p]
  linear_combination (1-x)*ε1 + x*hd

end
end SPR.N8.Window445
