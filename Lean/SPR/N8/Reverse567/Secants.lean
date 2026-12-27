import SPR.N8.Reverse567.Choice

/-!
# Secants of the common head factor at the two terminal contacts
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

variable {w t : ℝ}

theorem pq (B : Frame) : B.p < B.q := B.pN.trans (B.Nδ.trans B.δq)
theorem γp' (B : Frame) : B.γ < B.p := B.γn.trans (B.ny.trans (B.yj.trans B.jp))
theorem Ap' (B : Frame) : B.A < B.p := B.Av.trans (B.vd.trans (B.dx.trans
  (B.xk.trans (B.kγ.trans B.γp'))))
theorem up' (B : Frame) : B.u < B.p := B.uA.trans B.Ap'
theorem wp (P : B.Pivot w) : w < B.p := P.bounds.2.trans_lt B.up'
theorem wq (P : B.Pivot w) : w < B.q := (wp P).trans B.pq

def diff (B : Frame) (w : ℝ) := 1/(B.p-w)-1/(B.q-w)

theorem dpos (hw : w < B.p) : 0 < B.diff w :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (sub_pos.mpr hw) (sub_lt_sub_right B.pq _))

theorem dmono {a : ℝ} (h : w < a) (ha : a < B.p) : B.diff w < B.diff a := by
  have eq {t : ℝ} (ht : t < B.p) : B.diff t = (B.q-B.p)/((B.q-t)*(B.p-t)) := by
    have hp := sub_pos.mpr ht
    have hq := sub_pos.mpr (ht.trans B.pq)
    unfold diff
    field_simp
    ring
  rw [eq (h.trans ha),eq ha]
  apply div_lt_div_of_pos_left (sub_pos.mpr B.pq)
    (mul_pos (sub_pos.mpr (ha.trans B.pq)) (sub_pos.mpr ha))
  exact mul_lt_mul_of_pos (sub_lt_sub_left h _) (sub_lt_sub_left h _)
    (sub_pos.mpr (ha.trans B.pq)) (sub_pos.mpr (h.trans ha))

def full (B : Frame) (w t : ℝ) :=
  (t - B.r) * (t - B.s) * (t - B.ρ) * (t - B.π) / ((t - B.c) * (t - B.ξ) * (t - B.A) * (t - w))

def Steep (B : Frame) (w : ℝ) : Prop :=
  B.G * w * B.diff w < B.W w * (B.full w B.p - B.full w B.q)

theorem fullPos (P : B.Pivot w) (h : B.A < t) : 0 < B.full w t := by
  have hs := B.sA.trans h
  have hw := P.wi.trans (B.iA.trans h)
  exact div_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr (B.rs.trans hs))
    (sub_pos.mpr hs)) (sub_pos.mpr (B.ρs.trans hs))) (sub_pos.mpr (B.πs.trans hs)))
    (mul_pos (mul_pos (mul_pos (sub_pos.mpr (B.cs.trans hs))
      (sub_pos.mpr (B.ξs.trans hs))) (sub_pos.mpr h)) (sub_pos.mpr hw))

theorem priceEq (P : B.Pivot w) : B.price w * w = B.W w * (w - B.α) := by
  have hw := P.pw
  unfold price
  field_simp

/-- Move the common price comparison to a divided difference. -/
theorem steepOf (P : B.Pivot w) {m : ℝ} (hp : B.G ≤ B.price w * m)
    (hd : (w - B.α) * m * B.diff w < B.full w B.p - B.full w B.q) : B.Steep w := by
  have he := congrArg (fun z => z*m*B.diff w) (priceEq P)
  dsimp only at he
  unfold Steep
  linarith only [he,mul_lt_mul_of_pos_left hd P.ws,
    mul_le_mul_of_nonneg_right hp (mul_pos P.pw (dpos (wp P))).le]

end Frame

end
end SPR.N8.Reverse567
