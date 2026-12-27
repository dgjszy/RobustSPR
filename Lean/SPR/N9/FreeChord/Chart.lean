import SPR.N9.FreeChord.Seventh

/-!
# The fifth contact as origin and the true late odd root as unit
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

open FreeChord

def lateUnit := C.n - C.v
def normPt (t : ℝ) := (t - C.v) / C.lateUnit
def backPt (t : ℝ) := C.lateUnit / (t - C.v)
def highRate := C.lo * C.lead false false / (C.hi * C.lead true true)
def upperShape (t : ℝ) := (t - C.r) * (t - C.s) / ((t - C.c) * (t - C.ξ))
def φ (t : ℝ) := C.upperShape t * ((t - C.ρ) * (t - C.π) / (t * (t - C.K)))
def relRate (t : ℝ) := C.φ t / C.φ C.q
def priceSlope := (1 - C.relRate C.p) / (C.backPt C.p - C.backPt C.q)

theorem vn : C.v < C.n := C.vk.trans C.kn
theorem vγ : C.v < C.γ := C.vk.trans (C.kY.trans C.Yγ)
theorem vx : C.v < C.x := C.vd.trans C.dx
theorem vy : C.v < C.y := C.vn.trans C.ny
theorem vh : C.v < C.h := C.vk.trans C.kh
theorem yp : C.y < C.p := C.yj.trans C.jp
theorem vp : C.v < C.p := C.vj.trans C.jp
theorem vq : C.v < C.q := C.vp.trans C.pq
theorem rv : C.r < C.v := C.ra.trans (C.ac.trans (C.cs.trans C.sv))
theorem cv : C.c < C.v := C.cs.trans C.sv
theorem πv : C.π < C.v := C.πi.trans C.iv
theorem ξv : C.ξ < C.v := C.ξs.trans C.sv
theorem ρv : C.ρ < C.v := C.ρc.trans C.cv
theorem vpos : 0 < C.v := C.zpos.trans C.zv
theorem lateUnit_pos : 0 < C.lateUnit := sub_pos.mpr C.vn

theorem normPt_mono : StrictMono C.normPt := fun _ _ h =>
  div_lt_div_of_pos_right (sub_lt_sub_right h _) C.lateUnit_pos

theorem normPt_v : C.normPt C.v = 0 := by rw [normPt,sub_self,zero_div]
theorem normPt_n : C.normPt C.n = 1 := div_self C.lateUnit_pos.ne'
theorem normPt_pos {t : ℝ} (ht : C.v < t) : 0 < C.normPt t :=
  C.normPt_v.symm.trans_lt (C.normPt_mono ht)
theorem backPt_pos {t : ℝ} (ht : C.v < t) : 0 < C.backPt t :=
  div_pos C.lateUnit_pos (sub_pos.mpr ht)
theorem backPt_inv {t : ℝ} (ht : C.v < t) : C.backPt t * C.normPt t = 1 :=
  by
    have := C.lateUnit_pos
    have := sub_pos.mpr ht
    unfold backPt normPt
    field_simp

theorem backPt_anti {x y : ℝ} (hx : C.v < x) (hy : x < y) : C.backPt y < C.backPt x :=
  div_lt_div_of_pos_left C.lateUnit_pos (sub_pos.mpr hx) (sub_lt_sub_right hy _)

theorem fee_span : C.backPt C.q < C.backPt C.p := C.backPt_anti C.vp C.pq

theorem upperShape_pos {t : ℝ} (ht : C.v ≤ t) : 0 < C.upperShape t :=
  div_pos (mul_pos (sub_pos.mpr (C.rv.trans_le ht)) (sub_pos.mpr (C.sv.trans_le ht)))
    (mul_pos (sub_pos.mpr (C.cv.trans_le ht)) (sub_pos.mpr (C.ξv.trans_le ht)))

theorem φ_pos {t : ℝ} (ht : C.v ≤ t) : 0 < C.φ t :=
  mul_pos (C.upperShape_pos ht)
    (div_pos (mul_pos (sub_pos.mpr (C.ρv.trans_le ht)) (sub_pos.mpr (C.πv.trans_le ht)))
      (mul_pos (C.vpos.trans_le ht) (sub_pos.mpr (C.Kv.trans_le ht))))

theorem slope_eq : 1 - C.priceSlope * (C.backPt C.p - C.backPt C.q) = C.relRate C.p := by
  rw [priceSlope,div_mul_cancel₀ _ (sub_pos.mpr C.fee_span).ne',sub_sub_cancel]


def chord : Chord where
  S := C.backPt C.p
  T := C.backPt C.q
  L := C.backPt C.h
  C := C.normPt C.γ
  d := C.priceSlope
  tp := C.backPt_pos C.vq
  ts := C.fee_span
  so := (div_lt_one (sub_pos.mpr C.vp)).mpr (sub_lt_sub_right C.np _)
  lo := (one_lt_div (sub_pos.mpr C.vh)).mpr (sub_lt_sub_right C.hn _)
  cp := C.normPt_pos C.vγ
  co := (C.normPt_mono C.γn).trans_eq C.normPt_n
  ratio := by rw [C.slope_eq]; exact div_pos (C.φ_pos C.vp.le) (C.φ_pos C.vq.le)

end SPR.N9.FreePin.Layout
end
