import SPR.N8.Late566.Bend
import SPR.N8.Late566.Cubic
import SPR.N8.Twin.Factor

/-!
# Same denominator on the entire terminal window
-/

namespace SPR.N8.Late566

noncomputable section

open TailPeak Polynomial

/-- Only the indicated order and the actual cubic gap enter the peak argument. -/
structure Window where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  m : ℝ
  j : ℝ
  p : ℝ
  q : ℝ
  L : Twin.Pair
  D : ℝ[X]
  o : ℝ
  ap : 0 < a
  ab : a < b
  bc : b < c
  cd : c < d
  dm : d < m
  mj : m < j
  jp : j < p
  pq : p < q
  dist : 2 * c < p + b
  op : 0 < o
  dd : D.natDegree ≤ 3
  nn : ∀ i, 0 ≤ D.coeff i
  pos : ∀ t, 0 < t → 0 < D.eval t

namespace Window

variable (W : Window)

def num (x : ℝ) := ((x - W.a) * (x - W.b) * (x - W.m)) ^ 2 * W.L.val x
def den (x : ℝ) := x * ((x - W.c) * (x - W.d) * (x - W.j)) * (W.o * W.D.eval x)
def B (x : ℝ) := 2 * x * (x - W.L.m) / W.L.val x
def C (x : ℝ) := x ^ 2 / W.L.val x

theorem dp : 0 < W.d := W.ap.trans (W.ab.trans (W.bc.trans W.cd))
theorem mp : 0 < W.m := W.dp.trans W.dm
theorem pp : 0 < W.p := W.mp.trans (W.mj.trans W.jp)

variable {t : ℝ} (ht : W.p < t)
include ht

theorem jt : W.j < t := W.jp.trans ht
theorem mt : W.m < t := W.mj.trans (W.jt ht)
theorem dt : W.d < t := W.dm.trans (W.mt ht)
theorem ct : W.c < t := W.cd.trans (W.dt ht)
theorem bt : W.b < t := W.bc.trans (W.ct ht)
theorem at' : W.a < t := W.ab.trans (W.bt ht)
theorem tp : 0 < t := W.pp.trans ht

omit ht in
theorem positive {x : ℝ} (hx : W.p ≤ x) : 0 < W.den x := by
  have hp := W.pp.trans_le hx
  have hj := W.jp.trans_le hx
  have hd := W.dm.trans (W.mj.trans hj)
  exact mul_pos (mul_pos hp (mul_pos (mul_pos (sub_pos.mpr (W.cd.trans hd))
    (sub_pos.mpr hd)) (sub_pos.mpr hj))) (mul_pos W.op (W.pos _ hp))

omit ht in
theorem line {x : ℝ} (h : x < t) :
    Log t (fun y => y - x) (1 + x / (t - x)) ((1 + x / (t - x)) ^ 2) := by
  rw [show 1 + x / (t - x) = t / (t - x) by field_simp [(sub_pos.mpr h).ne']; ring]
  exact Log.line h.ne

omit ht in
theorem quadratic (hl : 0 < W.L.val t) :
    Log t W.L.val (W.B t) ((W.B t) ^ 2 - 2 * W.C t) := by
  unfold Log
  dsimp only [B, C]
  rw [sub_sub_cancel, mul_div_cancel₀ _ hl.ne', mul_left_comm, mul_div_cancel₀ _ hl.ne']
  refine ⟨fun _ => 0, continuous_const, fun z => ?_⟩
  dsimp only [Twin.Pair.val, Twin.quad]
  ring

end Window

end
end SPR.N8.Late566
