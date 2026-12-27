import SPR.N9.Relay.RiseAt

/-!
# Strict monotonicity of the remaining low-root ratios
-/

namespace SPR.N9.Relay

noncomputable section


open Polynomial Normal Fall Bands Ratio

namespace Rows

variable (T : Rows)


def piece (a b t : ℝ) := (a-t)/(1-t/b)

theorem piece_pos {a b t : ℝ} (hp : 0 < a) (h : t < a) (k : a < b) : 0 < piece a b t :=
  div_pos (sub_pos.mpr h) (sub_pos.mpr ((div_lt_one (hp.trans k)).mpr (h.trans k)))

theorem piece_lt {a b t x : ℝ} (hp : 0 < a) (h : t < x) (hx : x < a) (k : a < b) :
    piece a b x < piece a b t := by
  have hb := hp.trans k
  have hy := sub_pos.mpr ((div_lt_one hb).mpr (hx.trans k))
  have ht := sub_pos.mpr ((div_lt_one hb).mpr ((h.trans hx).trans k))
  rw [piece,piece,div_lt_div_iff₀ hy ht]
  field_simp
  linarith only [mul_pos (sub_pos.mpr k) (sub_pos.mpr h)]

def off (t : ℝ) :=
  piece T.A T.v t * piece T.j T.p t * piece T.N T.p t * piece T.W T.q t

theorem cA : T.c < T.A := T.F.cπ.trans (T.F.πi.trans T.F.iA)
theorem cj : T.c < T.j := T.F.cv.trans (T.F.vh.trans T.F.hj)
theorem cN : T.c < T.N := T.F.cv.trans (T.F.vh.trans T.F.hN)
theorem cW : T.c < T.W := T.cN.trans (T.F.Nn.trans T.F.nW)
theorem Np : T.N < T.p := T.F.Nl.trans T.lp

theorem off_pos {t : ℝ} (h : t < T.c) : 0 < T.off t :=
  mul_pos (mul_pos (mul_pos (piece_pos (T.cp.trans T.cA) (h.trans T.cA) T.F.Av)
    (piece_pos T.jp' (h.trans T.cj) T.jp))
    (piece_pos (T.cp.trans T.cN) (h.trans T.cN) T.Np))
    (piece_pos (T.cp.trans T.cW) (h.trans T.cW) T.Wq)

theorem off_lt {t x : ℝ} (h : t < x) (hx : x < T.c) : T.off x < T.off t := by
  have aux {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hab : a < b) (hcd : c < d) :
      a*c < b*d := mul_lt_mul hab hcd.le hc (ha.trans hab).le
  have h₁ := piece_pos (T.cp.trans T.cA) (hx.trans T.cA) T.F.Av
  have h₂ := piece_pos T.jp' (hx.trans T.cj) T.jp
  have h₃ := piece_pos (T.cp.trans T.cN) (hx.trans T.cN) T.Np
  have h₄ := piece_pos (T.cp.trans T.cW) (hx.trans T.cW) T.Wq
  exact aux (mul_pos (mul_pos h₁ h₂) h₃) h₄
    (aux (mul_pos h₁ h₂) h₃
      (aux h₁ h₂ (piece_lt (T.cp.trans T.cA) h (hx.trans T.cA) T.F.Av)
        (piece_lt T.jp' h (hx.trans T.cj) T.jp))
      (piece_lt (T.cp.trans T.cN) h (hx.trans T.cN) T.Np))
    (piece_lt (T.cp.trans T.cW) h (hx.trans T.cW) T.Wq)

theorem phi_pos {t : ℝ} (h : t < T.c) : 0 < T.phi t := by
  have hp {x : ℝ} (k : T.c ≤ x) : 0 < 1-t/x :=
    sub_pos.mpr ((div_lt_one (T.cp.trans_le k)).mpr (h.trans_le k))
  have hq := T.F.cv.trans T.vq
  exact div_pos (mul_pos (mul_pos (hp le_rfl) (hp (T.F.cv.trans T.F.vd).le))
    (hp (hq.trans T.qz).le)) (mul_pos (mul_pos (sq_pos_of_pos (hp T.cu.le)) (hp T.F.cv.le))
      (hp hq.le))

end Rows

end
end SPR.N9.Relay

