import SPR.N9.Laurent.Secants
import SPR.N9.Laurent.Residual
import SPR.N9.Laurent.Tangent
import SPR.N9.Laurent.Line

/-!
# Reading a strict upper bound on the admissible slope from the final contact
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)


open Five (Up frac fracDerivative)
open Tail56 (shift)

theorem increasing : Up F.A.p (F.G false) := by
  have ht := F.A.ppos
  have hn := F.B.lower_pos (F.B.hm.trans F.B.mp) F.B.pl
  have hl : 0 < F.L F.A.p := by
    rw [F.Leq,show F.A.p - F.I.ρ = F.B.p from add_sub_cancel_right _ _]
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hn (sq_nonneg _)) (sq_nonneg _)
  have ha : Up F.A.p (slowDiv F.M F.q) := by
    refine ⟨div_pos hl ht,_,slow_deriv ht,sub_nonneg.mpr ?_⟩
    rw [div_le_one (sq_pos_of_pos ht)]
    linarith only [F.upper,mul_lt_mul_of_pos_right F.A.mp ht]
  have hτ := F.A.τx.trans (F.A.xm.trans F.A.mp)
  have hp := F.rs.trans hτ
  have hc : Up F.A.p (frac F.I.ρ F.A.τ) :=
    ⟨div_pos (sub_pos.mpr hτ) (sub_pos.mpr hp),_,fracDerivative hp _,
      div_nonneg (sub_nonneg.mpr F.rs.le) (sq_nonneg _)⟩
  unfold G
  simp only [shift,Bool.false_eq_true,if_false,div_one]
  exact (ha.mul hc.sq).mul F.upMain

theorem rightSlope {v : ℝ} (hv : HasDerivAt (F.test false) v F.A.p) :
    min (2 * F.A.p / (F.A.p - F.o)) F.n * F.test false F.A.p ≤ F.A.p * v := by
  obtain ⟨H⟩ := F.factor
  obtain ⟨hg,u,hu,h₀⟩ := F.increasing
  obtain ⟨hj,j,dj,hh⟩ := F.extra false H
  obtain ⟨hy,h₂⟩ := F.equalRight false H ((hu.mul ((F.simple _).fun_pow 2)).add dj) hv
  rw [← hy,← h₂]
  let k := min (2 * F.A.p / (F.A.p - F.o)) F.n
  have hl : k ≤ 2 * F.A.p / (F.A.p - F.o) := min_le_left _ _
  have hn : k ≤ F.n := min_le_right _ _
  rw [le_div_iff₀ F.kp] at hl
  change F.n * F.J false H.C H.σ F.A.p / F.A.p ≤ j at hh
  rw [div_le_iff₀ F.A.ppos] at hh
  norm_num [line]
  unfold k at hl hn
  linarith only [hh,mul_le_mul_of_nonneg_right hn hj.le,
    mul_le_mul_of_nonneg_right hl (mul_pos (mul_pos hg (sq_pos_of_pos F.I.zp)) F.kp).le,
    mul_nonneg (mul_nonneg F.A.ppos.le h₀) (sq_nonneg (F.I.ζ * (F.A.p - F.o)))]

end Frame

end
end SPR.N9.Laurent

