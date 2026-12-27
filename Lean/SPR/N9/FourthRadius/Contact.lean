import SPR.N9.TwelveSingle.Rate
import SPR.N9.Pole44.Board

/-!
# Reading the width derivative at the real fourth contact

The two summands do not vanish separately. Positivity of the width
and a local minimum suffice even for zeros of multiplicity above two.
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 Fourth Filter Topology Polynomial
variable (C : Chart) {hs : C.row = 6} {L : Twin.Pair}

def removal (t : ℝ) :=
  C.lo * ((C.c - t) * (C.d - t) * (C.j - t)) * C.W.eval t

theorem fourth_corner (t : ℝ) :
    (C.S true true).eval t + C.removal t = (C.S false true).eval t := by
  rw [C.opposite t true]
  unfold removal
  rw [← mul_assoc (C.scale false), ← mul_assoc (C.scale false), C.cancelC]
  rfl

theorem upper_w : 0 < (C.S true true).eval C.w := by
  have hw := C.τp.trans C.τw
  have hd := C.ws.trans C.sd
  have hj := C.ws.trans C.sj
  have hh : C.removal C.w < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg C.lop
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr C.cw)
        (sub_pos.mpr hd)) (sub_pos.mpr hj))) ((C.width false).pos _ hw)
  linarith only [hh, (C.fourth_corner C.w).trans C.at_w]

theorem residual_w (hu : C.Upper hs L) : 0 < L.val C.w := by
  have he := C.upper_w
  rw [hu] at he
  change 0 < C.scale true * (L.val C.w * (C.w - C.a) ^ 2 * (C.w - C.b) ^ 2 * (C.w - C.m) ^ 2) at he
  exact pos_of_mul_pos_left (pos_of_mul_pos_left (pos_of_mul_pos_left
    (pos_of_mul_pos_right he (C.sp _).le) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)

def localSpeed (L : Twin.Pair) := 2 * (C.w - L.m) / L.val C.w

theorem upper_speed (hu : C.Upper hs L) :
    Rate C.w (fun t => (C.S true true).eval t)
      (C.localSpeed L + 2 * (1 / (C.w - C.a)) + 2 * (1 / (C.w - C.b)) + 2 * (1 / (C.w - C.m))) := by
  have hl : Rate C.w L.val (C.localSpeed L) := by
    unfold Rate localSpeed
    rw [mul_div_cancel₀ _ (C.residual_w hu).ne']
    exact L.deriv _
  have hb := C.bc.trans C.cw
  have hd := (Rate.constant (t := C.w) (C.scale true)).mul (((hl.mul
    (Rate.linear (C.ab.trans hb).ne').square).mul (Rate.linear hb.ne').square).mul
      (Rate.linear C.wm.ne).square)
  rw [zero_add] at hd
  simp_rw [show ∀ t, (C.S true true).eval t = C.scale true *
    (L.val t * (C.a - t) ^ 2 * (C.b - t) ^ 2 * (C.m - t) ^ 2) from fun t => by
      rw [hu, sub_sq_comm C.a t, sub_sq_comm C.b t, sub_sq_comm C.m t]
      rfl]
  exact hd

theorem remove_speed :
    Rate C.w C.removal (1 / (C.w - C.c) + 1 / (C.w - C.d) + 1 / (C.w - C.j) +
      Middle.slope C.W C.w) := by
  have hd : Rate C.w (fun t => C.W.eval t) (Middle.slope C.W C.w) := by
    unfold Rate Middle.slope
    have hp : 0 < C.W.eval C.w := (C.width false).pos _ (C.τp.trans C.τw)
    rw [mul_div_cancel₀ _ hp.ne']
    exact C.W.hasDerivAt _
  have hx := ((Rate.constant (t := C.w) C.lo).mul (((Rate.linear C.cw.ne').mul
    (Rate.linear (C.ws.trans C.sd).ne)).mul (Rate.linear (C.ws.trans C.sj).ne))).mul hd
  rw [zero_add] at hx
  exact hx

theorem fourth_station (hu : C.Upper hs L) :
    C.localSpeed L + 2 * (1 / (C.w - C.a)) + 2 * (1 / (C.w - C.b)) + 2 * (1 / (C.w - C.m)) =
      1 / (C.w - C.c) + 1 / (C.w - C.d) + 1 / (C.w - C.j) + Middle.slope C.W C.w := by
  have he := (C.fourth_corner C.w).trans C.at_w
  refine (C.upper_speed hu).equal C.remove_speed ?_ he C.upper_w
  filter_upwards [lt_mem_nhds (C.τp.trans C.τw)] with t ht
  change (C.S true true).eval C.w + C.removal C.w ≤ (C.S true true).eval t + C.removal t
  rw [he, C.fourth_corner]
  exact (C.sheet false true).nonneg _ ht.le

end
end SPR.N9.Pole44.Chart
