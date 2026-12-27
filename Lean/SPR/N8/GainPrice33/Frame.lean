import SPR.N8.Short33.Branches
import SPR.N8.Gain33.Exclude

/-!
# The special pivot at the second upper even root
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

def r := R.i - R.B

/-- At π the early product has one factor at the pivot, and the other
equals the shifted gap from B to i in the chosen units. -/
structure AtPi : Prop where
  short : R.C < 1
  rp : 0 < R.r
  less : R.r ≤ R.τ
  prod : R.T = R.r * R.τ

def U' := R.n + R.τ
def spend := (1 + 2 * R.τ) * (R.n + R.τ)
def save := R.n + 2 * R.z * R.τ + 2 * R.τ ^ 2
def discount := R.save / R.spend

def gainScene : Gain33.Scene := ⟨R.z, R.D, R.l - R.δ, R.τ, R.m⟩

theorem gain_n : R.gainScene.n = R.n := R.n_eq
theorem gain_C : R.gainScene.C = R.C := R.scene_C
theorem gain_E : R.gainScene.E = R.E := R.E_eq
theorem gain_δ : R.gainScene.δ = R.δ := R.scene_δ
theorem gain_L : R.gainScene.L = R.L := R.scene_L
theorem gain_U : R.gainScene.U = R.n + R.τ := R.scene_U
theorem gain_s : R.gainScene.s = R.s := R.scene_s

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem gain_valid (p : R.AtPi) : R.gainScene.Valid :=
  ⟨H.zp, H.Dp, sub_pos.mpr (H.dq.trans H.ql), H.τp, H.mp, H.m1,
    R.gain_s ▸ H.s_lt, R.gain_C ▸ p.short⟩

theorem discount_pos : 0 < R.discount := by
  have hn := H.np
  have hz := H.zp
  have ht := H.τp
  unfold Frame.discount Frame.save Frame.spend
  positivity

theorem discount_bound (p : R.AtPi) :
    R.discount ≤ 1 - R.r / (R.y + R.τ) := by
  have hn := H.np
  have ht := H.τp
  have h₁ : R.r ≤ 1 := by unfold Frame.r;linarith only [H.i1, H.Bp]
  have h₂ := mul_le_mul_of_nonneg_left h₁ ht
  apply le_trans _ (sub_le_sub_left (div_le_div_of_nonneg_left p.rp.le
    (add_pos_of_pos_of_nonneg hn ht) (add_le_add_left H.ny.le _)) 1)
  unfold Frame.discount Frame.spend Frame.save Frame.z
  field_simp
  linarith only [p.less, h₂]

end Valid

end
end SPR.N8.Tail33
