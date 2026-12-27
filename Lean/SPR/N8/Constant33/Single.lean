import SPR.N8.Short33.Excess

/-!
# The remaining pole when the fitted line is constant or increasing
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

def residue := R.Y * R.O * (R.h - R.d) * (R.j - R.h) / (R.d * R.j)
def single (t : ℝ) := R.Y * R.O * R.h / (R.d * R.j) + R.residue / (R.h - t)
def V := R.O * R.z / R.n
def Ξ := (R.O - 1) / R.z * R.floor
def I := (R.n ^ 2 + R.n + 1) * R.E / (R.n * R.z * (R.n + 2))

/-- The first line fits below every observation when σ is nonpositive. -/
structure Level : Prop where
  v : 1 ≤ R.amp R.v
  x : 1 ≤ R.amp 1
  y : 1 ≤ R.amp R.y
  p : 1 ≤ R.amp R.p

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem level (h : R.Low) (hs : R.σ ≤ 0) : R.Level :=
  ⟨H.amp_ge h hs le_rfl H.vq.le, H.amp_ge h hs H.v1.le H.q1.le,
    H.amp_ge h hs (H.v1.trans H.y1).le H.yq.le, H.amp_ge h hs H.vp'.le H.pq.le⟩

theorem residue_pos : 0 < R.residue :=
  div_pos (mul_pos (mul_pos (mul_pos H.Yp H.Op) (sub_pos.mpr (H.d1.trans H.h1)))
    (sub_pos.mpr H.hj)) (mul_pos H.dp H.jpos)

theorem Vpos : 0 < R.V := div_pos (mul_pos H.Op H.zp) H.np
theorem Ξpos : 0 < R.Ξ := mul_pos (div_pos (sub_pos.mpr H.O1) H.zp) H.floor_pos
theorem Ipos : 0 < R.I := by
  have hn := H.np
  have hz := H.zp
  have he := H.Ep
  unfold Frame.I
  positivity

theorem single_eq {t : ℝ} (ht : t < R.l) (hh : R.h ≠ t) :
    R.O * R.Y - t * R.single t = R.N * R.F t := by
  have hd := H.dp
  have hj := H.jpos
  have hn := H.Np
  have h₀ := sub_ne_zero.mpr hh
  rw [H.F_eq ht, Frame.single, Frame.residue]
  field_simp
  ring

omit H in
theorem single_sub {s t : ℝ} (hs : R.h ≠ s) (ht : R.h ≠ t) :
    R.single t - R.single s = R.residue * (t - s) / ((R.h - t) * (R.h - s)) := by
  have h₁ := sub_ne_zero.mpr hs
  have h₂ := sub_ne_zero.mpr ht
  unfold Frame.single
  field_simp
  ring

end Valid

end
end SPR.N8.Tail33
