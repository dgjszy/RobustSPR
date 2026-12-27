import SPR.N9.Fall.Split
import SPR.N9.Fall.Bridge

/-!
# Both permissible low poles for the very same two readings
-/

namespace SPR.N9.Fall

noncomputable section


open Polynomial Bands Normal Ratio

namespace Frame

variable (F : Frame)


def T (x : ℝ) := (F.g-x)/(F.f-x)

structure Pole (e : ℝ) : Prop where
  pos : 0 < e
  le : e ≤ F.r
  price : F.T F.r * F.T F.α ≤ F.T e * F.T F.η

theorem T_pos {x : ℝ} (h : x < F.f) : 0 < F.T x :=
  div_pos (sub_pos.mpr (h.trans F.fg)) (sub_pos.mpr h)

theorem T_mono {x y : ℝ} (h : x < y) (k : y < F.f) : F.T x < F.T y := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (h.trans k)) (sub_pos.mpr k)).mpr
  linarith only [mul_pos (sub_pos.mpr F.fg) (sub_pos.mpr h)]

theorem basic : F.Pole F.r :=
  ⟨F.rp,le_rfl,mul_le_mul_of_nonneg_left (F.T_mono F.αη F.ηf).le (F.T_pos F.rf).le⟩

private theorem tilt {x y : ℝ} (hx : x < F.f) (hy : y < F.f) :
    F.T y / F.T x = 1+(F.g-F.f)*(y-x)/((F.f-y)*(F.g-x)) := by
  have h₀ := sub_pos.mpr hx
  have h₁ := sub_pos.mpr hy
  have h₂ := sub_pos.mpr (hx.trans F.fg)
  unfold T
  field_simp
  ring

theorem shifted (h : F.r + F.α < F.ξ) : F.Pole (min F.r (F.ξ-F.η)) := by
  rcases le_total F.r (F.ξ-F.η) with he | he
  · rw [min_eq_left he]
    exact F.basic
  rw [min_eq_right he]
  have hp := he.trans_lt F.rf
  refine ⟨sub_pos.mpr F.ηξ,he,?_⟩
  have hj : F.T F.α / F.T (F.ξ-F.η) ≤ F.T F.η / F.T F.r := by
    rw [F.tilt hp F.αf,F.tilt F.rf F.ηf]
    apply add_le_add_right
    have hm := sub_pos.mpr (F.ra.trans F.aη)
    have hf := sub_pos.mpr F.fg
    refine div_le_div₀ (mul_pos hf hm).le ?_ (mul_pos (sub_pos.mpr F.ηf)
      (sub_pos.mpr (F.rf.trans F.fg))) ?_
    · exact mul_le_mul_of_nonneg_left (by linarith only [h]) hf.le
    exact mul_le_mul (sub_le_sub_left F.αη.le _) (sub_le_sub_left he _)
      (sub_pos.mpr (F.rf.trans F.fg)).le (sub_pos.mpr F.αf).le
  rw [div_le_div_iff₀ (F.T_pos hp) (F.T_pos F.rf)] at hj
  rwa [mul_comm,mul_comm (F.T (F.ξ-F.η))]

variable {F} {e : ℝ}

def Pole.make (he : F.Pole e) (u : ℝ) (hu : F.s < u) (hv : u < F.v) : Cubic where
  e := e
  c := F.c
  u := u
  v := F.v
  d := F.d
  ep := he.pos
  ec := he.le.trans_lt F.rc
  cu := F.cs.trans hu
  uv := hv
  vd := F.vd

end Frame

end
end SPR.N9.Fall

