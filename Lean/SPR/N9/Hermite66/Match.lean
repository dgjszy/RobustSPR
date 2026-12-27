import SPR.N9.Hermite66.Basis

/-!
# Physical meaning of the certified forms
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)
namespace Window
variable (L : Window)

open Cross.Cone (N)

theorem matchJet (i j k : ℕ) (hj : j ≤ 1) (hk : k ≤ 1) (x : ℝ) :
    jet i j k (L.H+x) (L.U+x) (L.h+x) x =
    (L.val (L.basis i j k) x, L.slope (L.basis i j k) x, L.denom x) := by
  have h := L.basis_deriv i j k hj hk x
  dsimp only at h
  simp only [jet,N,val,slope,denom,h,L.basis_eval,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  congr 2
  ring

set_option maxHeartbeats 1000000 in
theorem matchRaw (i j k : ℕ) (hj : j ≤ 1) (hk : k ≤ 1) (s t : Bool) :
    raw i j k s t L.H L.a L.b (L.v-L.u) L.u =
      L.residual s t (L.basis i j k) := by
  have h : (L.basis i j k).eval L.h = L.h^i*L.U^(1-j)*L.H^(1-k) := by
    simpa only [add_zero] using L.basis_eval i j k 0
  dsimp only [raw]
  rw [show L.H+(L.v-L.u) = L.U by unfold H U; ring,
    show L.U+L.u = L.h by unfold U; ring]
  simp only [L.matchJet i j k hj hk,N,residual,h,c,Nat.cast_zero,Nat.cast_ofNat,mul_assoc]

theorem basis_nonneg (i : Fin 5) (j k : Fin 2) (s t : Bool)
    (hs : s = true → 5*L.c ≤ 2*L.H) :
    0 ≤ L.residual s t (L.basis i j k) := by
  rw [← L.matchRaw _ _ _ (by omega) (by omega)]
  cases s
  · exact general i j k t (sub_pos.mpr L.vh) L.ap L.bp (sub_nonneg.mpr L.uv.le) L.up.le
  · exact short i j k t L.ap L.bp (sub_nonneg.mpr L.uv.le) L.up.le (hs rfl)

end Window

end
end SPR.N9.Hermite66
