import SPR.N9.Bend.Physical
import SPR.N9.SplitGain.Compare

/-!
# The two physical zeros on the upper even edge
-/

namespace SPR.N9.Bend

noncomputable section


open SplitGain Normal

/-- No later contact enters the low root bound. -/
structure Pair where
  L : Frame
  second : Pin L.D 1 true

namespace Pair
variable (P : Pair)

abbrev b := P.second.t

theorem ηb : P.L.η < P.b := P.second.after true false 0 (by decide) (by decide)
theorem ρb : P.L.ρ < P.b := P.L.ρη.trans P.ηb
theorem ab : P.L.a < P.b := P.L.aη.trans P.ηb
theorem bc : P.b < P.L.c := P.second.right 2 (by decide) (by decide)
theorem bs : P.b < P.L.s := P.bc.trans P.L.cs
theorem bu : P.b < P.L.u := P.bs.trans P.L.su
theorem bv : P.b < P.L.v := P.bu.trans P.L.uv
theorem bd : P.b < P.L.d := P.bv.trans P.L.vd
theorem bh : P.b < P.L.h := P.bd.trans P.L.dh
theorem bj : P.b < P.L.j := P.bh.trans P.L.hj
theorem bl : P.b < P.L.l := P.bj.trans P.L.jl
theorem bz : P.b < P.L.z := P.bl.trans P.L.lz
theorem bπ : P.b < P.L.π := P.bc.trans P.L.cπ
theorem bB : P.b < P.L.B := P.bd.trans (P.L.df.trans P.L.fB)
theorem Bγ : P.L.B < P.L.γ := P.L.Bk.trans P.L.kγ
theorem L₃δ : P.L.L₃ < P.L.δ := P.L.ok.bands true false false true 2 3 (by decide)
theorem δo : P.L.δ < P.L.o := P.L.ok.bands false true true false 3 3 (by decide)
theorem bγ : P.b < P.L.γ := P.bB.trans P.Bγ
theorem bL₃ : P.b < P.L.L₃ := P.bγ.trans P.L.γL₃
theorem bδ : P.b < P.L.δ := P.bL₃.trans P.L₃δ
theorem bo : P.b < P.L.o := P.bδ.trans P.δo

def A (x : ℝ) := (x - P.b) / (x - P.L.a)

theorem line {x : ℝ} (hx : P.L.a ≠ x) :
    P.b - x = (P.L.a - x) * P.A x := by
  unfold A
  rw [← neg_sub x P.L.a,neg_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr hx.symm),neg_sub]

theorem four {x y z w : ℝ} (k : ℝ) (hx : P.L.a ≠ x) (hy : P.L.a ≠ y)
    (hz : P.L.a ≠ z) (hw : P.L.a ≠ w) :
    k * ((P.b - x) * (P.b - y) * (P.b - z) * (P.b - w)) =
      k * ((P.L.a - x) * (P.L.a - y) * (P.L.a - z) * (P.L.a - w)) *
        (P.A x * P.A y * P.A z * P.A w) := by
  rw [P.line hx,P.line hy,P.line hz,P.line hw]
  ac_rfl

theorem pos {x : ℝ} (hx : P.b < x) : 0 < P.A x :=
  div_pos (sub_pos.mpr hx) (sub_pos.mpr (P.ab.trans hx))

theorem cap {x : ℝ} (hx : P.b < x) : P.A x < 1 :=
  (div_lt_one (sub_pos.mpr (P.ab.trans hx))).mpr (sub_lt_sub_left P.ab _)

theorem inc {x y : ℝ} (hx : P.L.a < x) (hy : x < y) : P.A x < P.A y := by
  rw [A,A,div_lt_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr (hx.trans hy))]
  linarith only [mul_pos (sub_pos.mpr P.ab) (sub_pos.mpr hy)]

theorem zero_pos : 0 < P.A 0 :=
  div_pos_of_neg_of_neg (sub_neg.mpr P.second.pos) (sub_neg.mpr P.L.ap)

theorem zero_lt : P.A 0 < P.A P.L.r := by
  have hh : 0 < (0 - P.L.a) * (P.L.r - P.L.a) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr P.L.ap) (sub_neg.mpr P.L.ra)
  apply lt_of_mul_lt_mul_right _ hh.le
  rw [← mul_assoc,A,A,div_mul_cancel₀ _ (sub_ne_zero.mpr P.L.ap.ne),
    mul_left_comm _ (0 - P.L.a),div_mul_cancel₀ _ (sub_ne_zero.mpr P.L.ra.ne)]
  linarith only [mul_pos (sub_pos.mpr P.ab) P.L.rp]

end Pair

end
end SPR.N9.Bend

