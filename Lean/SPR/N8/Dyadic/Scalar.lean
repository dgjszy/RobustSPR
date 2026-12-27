import SPR.N8.Dyadic.Root

/-!
# Unit bounds, truncation, and contraction against known ranges
-/

namespace SPR.N8.Dyadic

noncomputable section

@[simp] theorem vhalf : val half = 1 / 2 := by norm_num [val, half, unit]

@[simp] theorem vmul (n a : ℕ) : val (n * a) = n * val a := by
  rw [val, Nat.cast_mul, mul_div_assoc]
  rfl

variable {a b : ℕ} {x y : ℝ}

theorem Lo.times (h : Lo a x) (n : ℕ) : Lo (n * a) ((n:ℝ) * x) :=
  (vmul n a).le.trans (mul_le_mul_of_nonneg_left h.le (by positivity))

theorem Hi.times (h : Hi a x) (n : ℕ) : Hi (n * a) ((n:ℝ) * x) :=
  ⟨mul_nonneg (by positivity) h.nn,
    (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _)).trans_eq (vmul n a).symm⟩

theorem Lo.drop (h : Lo a x) (he : b ≤ a) : Lo b x := (vle.mpr he).trans h.le
theorem Hi.lift (h : Hi a x) (he : a ≤ b) : Hi b x :=
  ⟨h.nn, h.le.trans (vle.mpr he)⟩

theorem Lo.ok (h : Lo a x) (k : Hi b x) : a ≤ b := vle.mp (h.le.trans k.le)
theorem Lo.lt (h : Lo a x) (k : Hi b y) (he : x < y) : a < b :=
  vlt.mp ((h.le.trans_lt he).trans_le k.le)
theorem Lo.lt_one (h : Lo a x) (he : x < 1) : a < unit := h.lt Hi.one he

theorem Lo.compl (h : Hi a x) (he : x ≤ 1) : Lo (unit - a) (1 - x) :=
  Lo.one.sub h he

theorem Hi.compl (h : Lo a x) (he : x ≤ 1) : Hi (unit - a) (1 - x) :=
  Hi.one.sub h he

/-- A quotient of the form (1 − x/y) known to be below the desired
nonnegative lower estimate. If y is unresolved, the estimate is zero. -/
theorem Hi.discount {z : ℝ} (h : Hi a x) (k : Lo b y) (hz : 0 ≤ z)
    (he : 1 - x / y ≤ z) : Lo (unit - Dyadic.cap a b) z := by
  by_cases hb : b = 0
  · simp only [hb, Dyadic.cap, beq_self_eq_true, if_true, Nat.sub_self]
    exact Lo.zero hz
  simp only [Dyadic.cap, beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, if_false]
  have hh := h.div k (Nat.pos_of_ne_zero hb)
  rcases le_total (quoHi a b) unit with hv | hv
  · unfold Lo
    rw [vsub hv, vone]
    exact (sub_le_sub_left hh.le _).trans he
  · rw [Nat.sub_eq_zero_of_le hv]
    exact Lo.zero hz

/-- A positive comparison with an unresolved divisor cannot produce
a spurious upper bound. -/
theorem Hi.ratio {z : ℝ} (h : Hi a x) (k : Lo b y) (hz : 0 ≤ z)
    (hu : z ≤ 1) (he : z ≤ x / y) : Hi (Dyadic.cap a b) z := by
  unfold Dyadic.cap
  split
  · exact Hi.one.to hz hu
  · rename_i hh
    exact (h.div k (Nat.pos_of_ne_zero fun e => hh (beq_iff_eq.mpr e))).to hz he

end
end SPR.N8.Dyadic
