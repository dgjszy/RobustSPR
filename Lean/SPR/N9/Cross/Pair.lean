import SPR.N9.Cross.Price

/-!
# Opposite prices with the same strictly intermediate point
-/

namespace SPR.N9.Cross

noncomputable section

/-- One set of reciprocal distances at a pair of early contacts. -/
structure Half where
  n : ℝ
  t : ℝ
  a : ℝ
  b : ℝ
  r : ℝ
  m : ℝ
  p : ℝ
  l : ℝ
  H : ℝ
  K : ℝ
  I : ℝ
  T : ℝ
  np : 0 < n
  tp : 0 < t
  lp : 0 < l
  rp : 1 < r
  ra : r < a
  ab : a < b
  Tp : 0 < T
  gap : T * b < 1
  nH : n < H
  nI : n < I
  IK : I < K
  chord : K - I < (p - l - t) * (1 + T * I)
  cost : 1120 * b * (2 * a - r + t + H + l - 2 * m - 2 * p - 4) + 656 * b ^ 2 ≤
    400 * (2 * a ^ 2 - r ^ 2 + t ^ 2 + m ^ 2 + 2 * p ^ 2)

namespace Half

variable {A B : Half}

/-- All five products use actual distances and the same pole of the spectrum. -/
structure Reads (A B : Half) : Prop where
  eq : B.n = A.n
  product : (A.n + A.t) * (A.n + B.t) = A.n * (A.n + 1)
  center : (A.H - A.n) * (B.K - A.n) = A.n * (A.n + 1)
  point : (A.I - A.n) * (B.I - A.n) = A.n * (A.n + 1)
  lo : B.l = f A.n A.r
  pa : B.p = f A.n A.a
  mb : B.m = f A.n A.b

def q (A B : Half) := (B.I - A.n) / (A.n + B.t)

theorem saving (B : Half) : 0 < B.p - B.l - B.t := by
  have hp := B.np.trans B.nI
  exact pos_of_mul_pos_left ((sub_pos.mpr B.IK).trans B.chord)
    (add_pos one_pos (mul_pos B.Tp hp)).le

theorem Reads.qp (h : Reads A B) : 0 < A.q B := by
  rw [q,← h.eq]
  exact div_pos (sub_pos.mpr B.nI) (add_pos B.np B.tp)

theorem Reads.cheap (h : Reads A B) : B.t < f A.n A.a := by
  rw [← h.pa]
  linarith only [B.saving,B.lp]

theorem Reads.far (h : Reads A B) : B.t < f A.n A.b := by
  apply h.cheap.trans
  have ha := zero_lt_one.trans (A.rp.trans A.ra)
  have hp := A.np
  have hb := ha.trans A.ab
  rw [f,f]
  field_simp
  linarith only [mul_pos (sub_pos.mpr A.ab) (add_pos hp one_pos)]

theorem Reads.positive (h : Reads A B) (e : Reads B A) :
    0 < price A.n B.t A.t A.a A.b B.b A.r (A.q B) A.H := by
  have ht := e.far
  rw [h.eq] at ht
  let C : Domain := ⟨A.n,B.t,A.t,A.a,A.b,B.b,A.q B,A.np,B.tp,A.tp,A.rp.trans A.ra,
    A.ab,B.rp.trans (B.ra.trans B.ab),h.qp,h.product,h.cheap,ht⟩
  have hI : B.I - C.n = (C.n + C.s) * C.q :=
    (mul_div_cancel₀ _ (add_pos A.np B.tp).ne').symm
  have hw : B.p - B.l - B.t ≤ C.p - C.s := by
    change _ ≤ f A.n A.a - B.t
    rw [← h.pa]
    linarith only [B.lp]
  have hz := C.center A.nH h.center hI B.Tp B.gap B.chord hw
  apply C.surplus A.rp A.ra _ hz
  change 0 < f A.n A.a - f A.n A.r - B.t
  rw [← h.pa,← h.lo]
  exact B.saving

end Half
end
end SPR.N9.Cross

