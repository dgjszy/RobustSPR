import SPR.N9.PeakCone.Window

/-!
# An explicit affine majorant valid on the entire left budget
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

namespace Params
variable (P : Params)

def base := max 0 (P.reward 3 10)
def ceiling := 44*(P.a-1)^3/(27*P.a)
def diff (x : ℝ) := total 4 P.a P.e x - P.base * P.fee 4 x

theorem bp : 0 ≤ P.base := le_max_left _ _

theorem ceiling_pos : 0 < P.ceiling :=
  div_pos (mul_pos (by norm_num) (pow_pos (sub_pos.mpr P.a1) _)) (mul_pos (by norm_num) P.ap)

theorem joint_scale :
    let z := den P.a P.e
    mix P.a P.e =
      15*z^3*(z+50)*(z-5) *
       (27*P.a*(P.a^2-P.reward 3 10) -
         44*(P.a-1)^3*(total 4 P.a P.e 10-P.reward 3 10 * P.fee 4 10)) := by
  dsimp only [mix,N,Nat.cast_ofNat]
  rw [P.gap_eq,← P.balance 3 (by norm_num : (0:ℝ) ≤ 10)]
  have ht := P.ratio 3 10
  have hf : probe 3 P.a P.e * P.fee 3 10 =
      3*(den P.a P.e+50)*den P.a P.e^3 := by
    rw [fee,mul_div_cancel₀ _ (P.pr 3).ne']; ring
  generalize den P.a P.e = z at ht hf ⊢
  linear_combination
    5*27*P.a*(z-5)*(P.a^2-P.reward 3 10)*hf -
    15*z^3*(z+50)*44*(P.a-1)^3*P.reward 3 10*ht

theorem majorant (w : P.Window) (h : P.a < 10/7) :
    P.base + P.ceiling * P.diff 10 ≤ P.a^2 := by
  have ha := P.ap
  have hp : 0 < 27*P.a := by positivity
  obtain ⟨hm,hp'⟩ := joint P.a1.le h w.low w.high w.strip
  unfold diff ceiling base
  rw [div_mul_eq_mul_div,← le_sub_iff_add_le',div_le_iff₀ hp]
  rcases le_total (P.reward 3 10) 0 with hb | hb
  · rw [max_eq_left hb]
    simp only [alone,N,Nat.cast_ofNat,Nat.cast_one] at hp'
    linarith only [hp']
  · rw [max_eq_right hb]
    rw [P.joint_scale] at hm
    have hd := P.dz
    have hu := sub_pos.mpr P.dp
    have h' := nonneg_of_mul_nonneg_right hm (by positivity)
    linarith only [h']

end Params

end
end SPR.N9.PeakCone
