import SPR.N9.Fifth115.Pin

/-!
# The exact shared affine interpolation at τ, v, x
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

def premium (t : ℝ) := (D.l-t)/(D.j-t)
def back (t : ℝ) := (D.n-t)/(D.ν-t)
def risk (t : ℝ) := (D.k-t)/(D.β-t)

def bundle (t : ℝ) := D.premium t * D.back t * D.risk t

theorem unbundle (t : ℝ) : D.scaleRoot t = (D.h-t)*D.bundle t := by
  unfold scaleRoot bundle premium back risk
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem bundle_pos : 0 < D.bundle D.τ := mul_pos (mul_pos
  (div_pos (sub_pos.mpr D.τl) (sub_pos.mpr D.τj))
  (div_pos (sub_pos.mpr D.τn) (sub_pos.mpr D.τν)))
  (div_pos (sub_pos.mpr D.τk) (sub_pos.mpr D.τβ))

theorem x_cost : 0 < D.orderCost D.x := by
  have ha := D.ατ.trans D.τx
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr (D.rs'.trans D.sx')) (sub_pos.mpr D.sx'))
    (sub_pos.mpr ha)) (mul_pos (mul_pos (sub_pos.mpr (D.cs.trans D.sx'))
      (D.αp.trans ha)) (sub_pos.mpr (D.ηb.trans D.bx)))

namespace Fifth
variable {D} (F : D.Fifth)

def frontScale := F.head * ((F.v-D.i)/(F.θ*(F.v-F.u)))
def frontTail (t : ℝ) := D.premium t * ((D.n-t)/(F.N-t))

theorem unroll : F.charge = F.frontScale * (D.h-F.v)*(D.k-F.v)*F.frontTail F.v := by
  unfold charge direction frontScale frontTail premium
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem interpolate (h : D.Live) :
    (D.x-F.v)*(D.initial*(D.h-D.τ)*D.bundle D.τ) =
    (D.x-D.τ)*(F.frontScale*(D.h-F.v)*(D.k-F.v)*F.frontTail F.v) +
    (F.v-D.τ)*(D.orderCost D.x*(D.x-D.i)*((D.h-D.x)*D.bundle D.x)) := by
  rw [mul_assoc D.initial,← D.unbundle,← D.unbundle,← F.unroll,← F.charge_eq,← h.x_eq,
    ← h.start_eq]
  ring
end Fifth

end
end SPR.N9.Twelve.Frame
