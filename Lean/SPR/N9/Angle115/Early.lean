import SPR.N9.Angle115.Six

/-!
# Two early residues in distance coordinates
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

def base (o : ℝ) := (D.r-o)*(D.s-o)*(D.π-o)/(D.a-o)

def debit (o : ℝ) := (D.c-o)*D.charge o*((D.s-D.a)/(D.s-o))

def slack := (D.s-D.c)*(D.π-D.c)

theorem short_base {o : ℝ} (ho : o < D.r) : 0 < D.base o := by
  have hc := ho.trans (D.ra.trans (D.ab'.trans D.bc))
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr ho) (sub_pos.mpr (hc.trans D.cs)))
    (sub_pos.mpr (hc.trans D.cπ))) (sub_pos.mpr (ho.trans D.ra))

theorem slack_pos : 0 < D.slack := mul_pos (sub_pos.mpr D.cs) (sub_pos.mpr D.cπ)

theorem base_eq (o : ℝ) (ho : o < D.r) :
    D.base o/(D.b-o) = (D.c-o)*D.zeroShare o := by
  have h := sub_pos.mpr (ho.trans (D.ra.trans (D.ab'.trans D.bc)))
  unfold base zeroShare
  field_simp

theorem pole_le {o : ℝ} (ho : o < D.r) :
    D.slack/(D.c-D.b) < (D.c-o)*D.poleShare o := by
  have hc := sub_pos.mpr (ho.trans (D.ra.trans (D.ab'.trans D.bc)))
  have ha := sub_pos.mpr (D.ab'.trans D.bc)
  have hb := sub_pos.mpr D.bc
  unfold poleShare slack
  field_simp
  linarith only [mul_pos (sub_pos.mpr D.ra) (mul_pos (sub_pos.mpr D.cs) (sub_pos.mpr D.cπ))]

namespace Live
variable {D} (h : D.Live)
include h

theorem pair_low {o : ℝ} (hp : 0 ≤ o) (ho : o < D.r) :
    (D.r-o)*(D.s-o) < (D.a-o)*(D.b-o) := by
  have hl := h.polar_cap hp ho
  have hz := (D.polar_positive ho).1
  have hm : D.zeroShare o < 1 := by linarith only [hl,hz]
  have ha := ho.trans D.ra
  have hb := ha.trans D.ab'
  have hc := hb.trans D.bc
  have he := (div_lt_one (mul_pos (mul_pos (sub_pos.mpr hc) (sub_pos.mpr ha))
    (sub_pos.mpr hb))).mp hm
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (hc.trans D.cπ)).le
  linarith only [he,mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) (sub_pos.mpr D.cπ)]
end Live

end
end SPR.N9.Twelve.Frame
