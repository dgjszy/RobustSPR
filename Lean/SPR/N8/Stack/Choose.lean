import SPR.N8.Stack.Transfers
import SPR.N8.Stack.Length

/-!
# Choosing the late factor at the physical scale
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Slice

variable {A : Central.Data} (P : Slice A)

theorem base (A : Central.Data) : Base A.toLayout A.r := by
  unfold Base
  dsimp only
  rw [mul_assoc,sq]
  have hx := A.uv.trans A.vx
  exact mul_le_mul_of_nonneg_left (mul_le_mul (left A.xy A.su.le hx)
    (left A.xy (A.ξb.trans A.bu).le hx) (dist_nonneg _ _ _) (dist_nonneg _ _ _))
    (dist_nonneg _ _ _)

theorem origin (h : A.r < (A.u - A.s) + (A.u - A.ξ)) : Base A.toLayout 0 := by
  unfold Base
  dsimp only
  rw [Central.Data.at_zero A.xp A.xy]
  exact (distance_product A.rp A.rs A.su (A.ap.trans A.aξ) (A.ξb.trans A.bu)
    (A.uv.trans A.vx) A.xy h).le

theorem descent {z : ℝ} (hz : z < A.x) (h : Base A.toLayout z) :
    quotient P.L P.R z A.y < quotient P.L P.R z A.x := by
  have hu := dist_small A.xy A.yN
  have hv := dist_small A.xy A.yn
  have hw := dist_small A.xy (A.yh.trans A.hl)
  have ht := P.late h
  dsimp only at ht
  have hf := ht.trans (mul_lt_of_lt_one_right (dist_pos hz A.xy)
    ((mul_lt_of_lt_one_right (mul_pos hu.1 hw.1) hv.2).trans
      ((mul_lt_of_lt_one_right hu.1 hw.2).trans hu.2)))
  have hx := sub_pos.mpr hz
  have hy := sub_pos.mpr (hz.trans A.xy)
  rw [ratioPair,Chord.dist,abs_of_pos hy,abs_of_pos hx,
    div_lt_div_iff₀ (mul_pos P.px.1 P.px.2) hx] at hf
  rw [quotient,quotient,div_lt_div_iff₀ hy hx]
  linarith only [hf]

theorem choose (A : Central.Data) : ∃ P : Slice A, A.b < P.R.m := by
  obtain ⟨P⟩ := extract A
  by_cases h : A.b < P.R.m
  · exact ⟨P,h⟩
  by_cases k : A.b < P.L.m
  · exact ⟨P.swap,k⟩
  have hl := le_of_not_gt k
  have hr := le_of_not_gt h
  have hs := low A.rp.le A.ra A.ab A.bx A.xy hl hr (P.descent A.xr (base A))
    P.pa.1 P.pb.1 P.pa.2 P.pb.2
  have ht := P.length hs.2.1 hs.2.2.1 hs.2.2.2
  have hf := low le_rfl A.ap A.ab A.bx A.xy hl hr (P.descent A.xp (origin ht))
    P.pa.1 P.pb.1 P.pa.2 P.pb.2
  exact False.elim (P.early_rise.not_ge hf.1.le)

end Slice

end
end SPR.N8.Stack
