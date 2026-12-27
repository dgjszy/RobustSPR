import SPR.N8.Projection566.Even
import SPR.N8.Projection566.Odd

/-!
# Transferring even-root spacing to bounds for the last two widths
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

theorem NI : P.N < P.I := P.NX.trans P.XI
theorem N_I : 0 < 1 - P.N / P.I :=
  sub_pos.mpr ((div_lt_one P.Ip).mpr P.NI)

theorem RI_pos : 0 < P.R P.I :=
  div_pos (mul_pos P.ap (sq_pos_of_pos P.Ip))
    (mul_pos (sub_pos.mpr ((mul_lt_of_lt_one_right P.ap P.I1).trans P.a1))
      (sub_pos.mpr P.I1))

theorem RX_pos : 0 < P.R P.X :=
  div_pos (mul_pos P.ap (sq_pos_of_pos P.Xp))
    (mul_pos (sub_pos.mpr ((mul_lt_of_lt_one_right P.ap P.X1).trans P.a1))
      (sub_pos.mpr P.X1))

theorem RI_N : P.R P.I < 1 - P.N / P.I :=
  P.RI.trans (mul_lt_of_lt_one_right P.N_I
    (sub_lt_self _ (div_pos (mul_pos (sub_pos.mpr P.Z1) P.Xp) P.Ip)))

theorem RI_one : P.R P.I < 1 :=
  P.RI_N.trans (sub_lt_self _ (div_pos P.Np P.Ip))

theorem N_even : P.N ≤ P.I * (1 - P.R P.I) := by
  have h := P.RI_N
  rw [lt_sub_comm, div_lt_iff₀ P.Ip, mul_comm] at h
  exact h.le

theorem RX_M : P.R P.X < P.M := P.RX.trans (mul_lt_of_lt_one_right P.Mp P.Z1)
theorem RX_Z : P.R P.X / P.M ≤ P.Z := (div_le_iff₀ P.Mp).mpr
  (P.RX.trans_eq (mul_comm _ _)).le

theorem Z_X : √(P.R P.X) ≤ P.Z :=
  (Real.sqrt_le_iff.mpr ⟨P.Zp.le, P.RX.le.trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_right P.MZ.le P.Zp.le)⟩)

theorem Z_I : 1 - P.I * (1 - √(P.R P.I)) / P.X ≤ P.Z := by
  have ht := mul_lt_mul_of_pos_right (sub_lt_sub_left P.MZ 1) P.Xp
  rw [mul_comm (1 - P.M) P.X, ← P.N_eq] at ht
  have hu := sub_lt_sub_left (div_lt_div_of_pos_right ht P.Ip) 1
  have hs := P.RI.trans (mul_lt_mul_of_pos_right hu (P.N_I.trans hu))
  rw [← sq] at hs
  have hx := (Real.sqrt_le_iff.mpr ⟨(P.N_I.trans hu).le, hs.le⟩)
  rw [le_sub_comm, div_le_iff₀ P.Ip] at hx
  rw [sub_le_comm, le_div_iff₀ P.Xp, mul_comm P.I]
  exact hx

theorem Z_N : 1 - P.I * (1 - P.R P.I / (1 - P.N / P.I)) / P.X ≤ P.Z := by
  have he := (div_lt_iff₀ P.N_I).mpr (P.RI.trans_eq (mul_comm _ _))
  rw [lt_sub_comm, div_lt_iff₀ P.Ip] at he
  rw [sub_le_comm, le_div_iff₀ P.Xp, mul_comm P.I]
  exact he.le

end Profile

end
end SPR.N8.Projection566
