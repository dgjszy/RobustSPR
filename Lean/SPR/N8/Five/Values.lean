import SPR.N8.Five.Quartic

/-!
# Readings of the projected quartic at zero and at the two odd contacts
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

namespace Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem fu : R.f < B.u := R.ft.trans B.τu
theorem gu : R.g < B.u := R.gb.trans_lt I.bu
theorem gv : R.g < B.v := R.gb.trans_lt I.bv
theorem fv : R.f < B.v := R.ft.trans B.τv
theorem vk : B.v < R.k := I.vo.trans_le R.ok
theorem vn : B.v < R.n := R.vk.trans R.kn

theorem datum :
    B.L.p * B.τ ^ 2 * B.x * B.y = B.u * B.v * R.f * R.g * R.k * R.n := by
  have h := P.one 0
  rw [R.eq,Interp.A,Layout.U,Layout.V,Layout.R,Twin.Pair.val,Twin.quad,Layout.T] at h
  linear_combination h

theorem node {t : ℝ} (ht : B.U t = 0) :
    I.ζ * (I.Ω - t) * (t - B.τ) ^ 2 * B.L.val t =
      (t - I.β) * (t - R.f) * (t - R.g) * (R.k - t) * (R.n - t) := by
  obtain ⟨_,_,he,_⟩ := P.cut
  have h := he t
  rw [Project.N,ht,R.eq,Layout.R] at h
  linear_combination -h

theorem firstNode :
    I.ζ * (I.Ω - B.u) * (B.u - B.τ) ^ 2 * B.L.val B.u =
      (B.u - I.β) * (B.u - R.f) * (B.u - R.g) * (R.k - B.u) * (R.n - B.u) :=
  R.node (by simp [Layout.U])

theorem secondNode :
    I.ζ * (I.Ω - B.v) * (B.v - B.τ) ^ 2 * B.L.val B.v =
      (B.v - I.β) * (B.v - R.f) * (B.v - R.g) * (R.k - B.v) * (R.n - B.v) :=
  R.node (by simp [Layout.U])

end Coordinates

end
end SPR.N8.Five
