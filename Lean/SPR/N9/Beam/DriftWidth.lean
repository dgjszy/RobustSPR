import SPR.N9.Beam.Width
import SPR.N9.Beam.DriftLine

/-!
# Keeping both physical quartics and both values in the same chart
-/

namespace SPR.N9.Beam

noncomputable section


open Polynomial SplitGain Normal
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (mean)

/-- A convex combination of the five ordinary monomials. -/
structure Paid (e z V a : ℝ) : Prop where
  lo : 0 ≤ a
  hi : a ≤ 4 * e
  one : 1 ≤ V
  line : (1 - 4 * e * z) * (V - 1) ≤ a * z

namespace View

variable (P : View)

def amount (o : Bool) := P.drift.m ^ 4 * (P.L.D.W o).eval P.L.u / (P.L.D.W o).eval P.L.v
def debt (o : Bool) := P.e * (4 - mean (P.L.D.W o) P.L.v)

theorem width (o : Bool) : Width (P.L.D.W o) :=
  ⟨(natDegree_sub_le ..).trans (max_le (P.L.ok.edge o true) (P.L.ok.edge o false)),
    P.L.ok.widths o,P.L.ok.pos o⟩

theorem pays (o : Bool) : Paid P.e P.z (P.amount o) (P.debt o) := by
  obtain ⟨h₁,h₂⟩ := Laurent.range (P.width o) P.L.vp
  have hv := P.L.ok.pos o P.L.v P.L.vp
  have hm : 1 ≤ P.drift.m := by rw [P.shift]; exact le_add_of_nonneg_right (mul_pos P.ep P.zp).le
  obtain ⟨ha,hb⟩ := width_chord (P.width o) P.L.vp hm P.pay
  refine ⟨mul_nonneg P.ep.le (sub_nonneg.mpr h₂),?_,(one_le_div hv).mpr ha,?_⟩
  · unfold debt
    linarith only [mul_nonneg P.ep.le h₁]
  apply le_of_mul_le_mul_right _ hv
  rw [mul_assoc,sub_mul (P.amount o),amount,div_mul_cancel₀ _ hv.ne',one_mul]
  rw [debt,mul_right_comm _ P.z,mul_assoc P.e,sub_mul 4,mean,div_mul_cancel₀ _ hv.ne']
  rw [show P.drift.m - 1 = P.e * P.z by rw [P.shift,add_sub_cancel_left]] at hb
  linarith only [hb]

theorem driftWidth (o : Bool) :
    Jet P.drift 4 (fun t => (P.L.D.W o).eval t) (P.amount o) (P.debt o) := by
  have hv := P.L.ok.pos o P.L.v P.L.vp
  constructor
  · exact (mul_div_cancel₀ _ hv.ne').symm
  have he : (P.debt o + (4 : ℕ) * P.drift.shift) / P.drift.w =
      (P.L.D.W o).derivative.eval P.L.v / (P.L.D.W o).eval P.L.v := by
    change (P.e * (4 - mean _ _) + (4 : ℕ) * -P.e) / -(P.L.v * P.e) = _
    have hp := P.ep
    have hp' := P.L.vp
    unfold mean
    norm_num
    field_simp
    ring
  rw [he]
  exact Quartet.polynomial _ hv

end View

end
end SPR.N9.Beam

