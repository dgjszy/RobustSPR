import SPR.N9.RightEven.Remainder

/-!
# The two prices use the same positive scale as the odd estimate
-/
namespace SPR.N9.RightEven
noncomputable section

open SecPair PairJet TwinFee RightPair

namespace Frame
variable (P : Frame)

def c := ((P.d + P.L) * P.V + P.h * P.L) / (P.d * P.M * P.h * P.L)
def c' (I : ℝ) := last P.d P.h P.V P.M P.c I
def aggregate := P.c + P.i * P.c' 0

def evalP (ρ π : ℝ) := (P.q - ρ) * (P.q - π) / ((P.q - P.α) * P.V)

/-- The relative value at q is fixed before charging the two widths. -/
def compatible (R : Jet) (r S : ℝ) :=
  val R true * P.V * r = S * (P.q - P.m)

theorem cp : 0 < P.c := by
  have hh := P.hp
  have hl := P.Lp
  have hm := P.Mp
  have hd := P.dp
  have hv := P.Vp
  unfold c
  positivity

theorem large : P.M ≤ P.V := by
  unfold M V
  linarith only [P.δq]

theorem c'p : 0 < P.c' 0 :=
  pos_of_mul_pos_right (P.cp.trans (last_zero P.dp P.hp P.Mp P.large P.cp)) P.Vp.le

theorem ap : 0 < P.aggregate :=
  add_pos P.cp (mul_pos (P.low.trans P.αi) P.c'p)

theorem normalize {R : Jet} {r S : ℝ} (h : P.compatible R r S) (hr : 0 < r) :
    P.U⁻¹ * (val P.core true * val R true) = S / (P.U * P.V * P.q * r) := by
  have a := P.Up
  have b := P.Vp
  have c := P.qp
  have d := sub_pos.mpr (P.mp.trans P.lt)
  simp only [core,val_mul,val_inv,Span.val_X,Span.val_shift,Span.high]
  unfold compatible at h
  field_simp
  linarith only [h]

end Frame

end
end SPR.N9.RightEven
