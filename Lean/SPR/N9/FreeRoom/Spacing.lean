import SPR.N9.FreeRoom.Scale

/-!
# Eliminating the unobserved last root by the physical odd width
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def roomSlope := (C.q - C.z + (C.K - C.z) + (C.ξ - C.z)) / C.oddMass
def roomMultiplier := 1 + (C.n - C.K) * C.roomSlope

theorem Kk : C.K < C.k := C.Kv.trans C.vk
theorem Kn : C.K < C.n := C.Kv.trans C.vn
theorem ξk : C.ξ < C.k := C.ξv.trans C.vk
theorem ξn : C.ξ < C.n := C.ξv.trans C.vn
theorem Nq : C.N < C.q := C.Nδ.trans C.δq

theorem oddMass_pos : 0 < C.oddMass := by
  have := sub_pos.mpr C.zK
  have := sub_pos.mpr C.zξ
  unfold oddMass
  positivity

theorem roomSlope_pos : 0 < C.roomSlope :=
  div_pos (add_pos (add_pos (sub_pos.mpr C.zq) (sub_pos.mpr C.zK)) (sub_pos.mpr C.zξ))
    C.oddMass_pos

theorem roomMultiplier_gt : 1 < C.roomMultiplier :=
  lt_add_of_pos_right _ (mul_pos (sub_pos.mpr C.Kn) C.roomSlope_pos)

theorem spread_charge :
    C.oddMass * (C.N - C.n - C.oddRoom) <
      (C.q - C.z + (C.K - C.z) + (C.ξ - C.z)) * (C.oddRoom * (C.n - C.K)) := by

  have ht := sub_pos.mpr (C.zv.trans (C.vn.trans C.nN))
  have hb := add_pos (add_pos ht (sub_pos.mpr C.zK)) (sub_pos.mpr C.zξ)
  exact C.spacing_ceiling.trans (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (sub_lt_self _ C.oddGap_pos) C.room_pos) hb |>.trans
      (mul_lt_mul_of_pos_right (by linarith only [C.Nq])
        (mul_pos C.room_pos (sub_pos.mpr C.Kn))))

theorem room_share :
    C.normPt C.N < 1 + C.roomShare * C.roomMultiplier := by
  apply lt_of_mul_lt_mul_right _ C.lateUnit_pos.le
  rw [normPt,div_mul_cancel₀ _ C.lateUnit_pos.ne',add_mul,one_mul,
    mul_right_comm,C.roomShare_unit,roomMultiplier,roomSlope]
  have hh := C.spread_charge
  unfold lateUnit
  have := C.oddMass_pos
  field_simp
  linarith only [hh]

theorem room_share_s : 1 < C.chord.S * (1 + C.roomShare * C.roomMultiplier) :=
  C.sN.trans (mul_lt_mul_of_pos_left C.room_share C.chord.sp)

theorem room_share_upper : C.oddRoom < C.k - C.K :=
  sub_lt_self _ C.oddGap_pos

theorem simple_scale :
    C.oddMass * (1 - C.fifthScale) < (C.k - C.K) * (C.n - C.K) :=
  C.scale_floor.trans ((mul_lt_mul_of_pos_left
    (sub_lt_self _ C.oddGap_pos) C.room_pos).trans
    (mul_lt_mul_of_pos_right C.room_share_upper (sub_pos.mpr C.Kn)))


end SPR.N9.FreePin.Layout
end
