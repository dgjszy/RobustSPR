import SPR.N9.Windows.Data

/-!
# The two true purchases in either orientation

The opposite width has degree at most four. Its degree enters only on
the right. All constants are evaluated before any projective change.
-/

namespace SPR.N9.Windows.Data

open Polynomial Set SPR.N8.Infinity

variable {D : Data} {L : Layout} (f : D.Fits L) (h : D.Valid)

noncomputable def mass (D : Data) := (-D.B.leadingCoeff) * (-(D.T false).leadingCoeff)

include f h

theorem t_value (x : ℝ) :
    (D.T false).eval x = -(D.T false).leadingCoeff * L.t x := by
  have hn : D.T false ≠ 0 := by
    intro he
    have hp := f.ta
    simp [he] at hp
  rw [(f.four h).factor hn,Layout.t]
  ring

theorem b_value (x : ℝ) : D.B.eval x = -D.B.leadingCoeff * L.h x := by
  rw [(f.two h).factor,Layout.h]
  ring

theorem mass_pos : 0 < D.mass := by
  have hp := f.ta
  rw [t_value f h] at hp
  have ht : 0 < L.t L.a :=
    mul_pos (mul_pos (mul_pos (sub_pos.mpr L.la)
      (sub_pos.mpr (L.ai.trans (L.ib.trans L.bm))))
      (sub_pos.mpr (L.ai.trans (L.iv.trans (L.vq.trans (L.qf.trans L.fr))))))
      (sub_pos.mpr (L.ai.trans (L.iv.trans (L.vr.trans L.rk))))
  exact mul_pos (f.two h).lead (pos_of_mul_pos_left hp ht.le)

theorem identity (x y : ℝ) :
    D.mass * (L.h x * L.t y) = D.B.eval x * (D.T false).eval y := by
  rw [b_value f h,t_value f h,mass]
  ring

theorem common {x : ℝ} (hx : L.g x = 0) :
    (D.sheet false false).eval x = D.mass * (L.h x * L.t x) := by
  have hg : D.G.eval x = 0 := by
    rw [(f.one h).factor,mul_assoc,mul_assoc]
    simpa only [Layout.g,mul_assoc,mul_zero] using
      congrArg (fun t ↦ -D.G.leadingCoeff * t) hx
  rw [sheet,eval_add,eval_mul,hg,zero_mul,zero_add,eval_mul,identity f h]

theorem purchase (j : Bool) {x y w z : ℝ} (hx : x ∈ Ioo L.p L.q)
    (hy : 0 < (D.T true).eval y) (hw : 0 < w) (hz : 0 < z)
    (he : D.second.eval y * w ≤ D.second.eval x * z) :
    D.mass * (L.h x * L.t y) * w < (D.sheet j false).eval x * z := by
  have hb : D.B.eval x < 0 := (f.two h).middle hx.1 hx.2
  have hs := h.nonneg j true x (L.p_pos.trans hx.1)
  rw [sheet,eval_add,eval_mul,eval_mul] at hs
  rw [second,eval_sub,eval_sub] at he
  have ht : -((D.T true).eval x * z) + (D.T false).eval x * z <
      (D.T false).eval y * w := by
    linarith only [he,mul_pos hy hw]
  rw [identity f h,sheet,eval_add,eval_mul,eval_mul]
  linear_combination mul_lt_mul_of_neg_left ht hb + z * hs

theorem left {x : ℝ} (hx : x ∈ Ioo L.p L.q) :
    D.mass * (L.h x * L.t L.p) < (D.sheet true false).eval x := by
  simpa only [mul_one] using purchase f h true hx f.tp zero_lt_one zero_lt_one
    (by simpa only [mul_one] using increasing h.e L.p_pos.le hx.1.le)

theorem right {x : ℝ} (hx : x ∈ Ioo L.p L.q) :
    D.mass * (L.h x * L.t L.q) * x ^ 4 < (D.sheet false false).eval x * L.q ^ 4 :=
  purchase f h false hx f.tq (pow_pos (L.p_pos.trans hx.1) _) (pow_pos L.q_pos _)
    (growth h.second h.e (L.p_pos.trans hx.1).le hx.2.le)

end SPR.N9.Windows.Data
