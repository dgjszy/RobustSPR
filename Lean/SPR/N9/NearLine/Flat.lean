import SPR.N9.NearLine.Chord
import SPR.N9.NearTable.Two

/-!
# The single remaining positive residue when the second pole is cancelled
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

def flat (t : ℝ) := (V.Y * V.Ω - V.N * V.reduced 0 t) / t
def massFlat := V.Y * V.Ω * (V.h - V.d) * (V.j - V.h) / (V.d * V.j)
def baseFlat := V.Y * V.Ω * V.h / (V.d * V.j)
def allowance := V.Ω * V.z / V.n
def bidFlat := (V.Ω - 1) * V.f V.m / V.z
def chargeFlat := V.atN V.m * V.E / (V.n * V.z)

theorem mass_flat_pos : 0 < V.massFlat :=
  div_pos (mul_pos (mul_pos (mul_pos V.Yp V.Ωp) (sub_pos.mpr V.dh))
    (sub_pos.mpr V.hj)) (mul_pos V.dp V.jpos)

theorem allowance_pos : 0 < V.allowance :=
  div_pos (mul_pos V.Ωp V.z_pos) V.n_pos
theorem bidFlat_pos : 0 < V.bidFlat :=
  div_pos (mul_pos (sub_pos.mpr V.Ω1) V.pay_pos') V.z_pos
theorem chargeFlat_pos : 0 < V.chargeFlat :=
  div_pos (mul_pos V.b_high_pos V.ep') (mul_pos V.n_pos V.z_pos)

theorem flat_eq {t : ℝ} (ht : 0 < t) (hh : V.h ≠ t) (hl : t < V.l) :
    V.flat t = V.baseFlat + V.massFlat / (V.h - t) := by
  have hd := V.dp
  have hj := V.jpos
  have hn := V.Np
  have hu := V.lp
  have h₁ := sub_ne_zero.mpr hh
  have h₂ := sub_pos.mpr hl
  unfold flat baseFlat massFlat reduced adjust J baseGain
  rw [zero_mul,sub_zero]
  field_simp
  ring

theorem flat_diff {t : ℝ} (hh : V.h < t) (ht : t < V.l) :
    V.flat V.p - V.flat t = V.massFlat / (V.p - V.h) * ((V.p - t) / (t - V.h)) := by
  have h₁ := sub_pos.mpr V.hP
  have h₂ := sub_pos.mpr hh
  rw [V.flat_eq V.pp V.hP.ne V.pl,V.flat_eq (V.hp.trans hh) hh.ne ht,
    ← neg_sub V.p V.h,← neg_sub t V.h]
  field_simp
  ring

end SPR.N9.FreeRate.View
end
