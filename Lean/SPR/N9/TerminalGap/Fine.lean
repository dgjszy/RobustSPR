import SPR.N9.TerminalGap.Station
import SPR.N9.TerminalGap.Bound

/-!
# A two-branch curvature test keeping the first upper contact

When the last derivative is nonnegative the increasing-secant estimate
alone suffices. Otherwise completing a square bounds each negative rate.
-/
namespace SPR.N9.TerminalGap
noncomputable section
variable {x d u p q j m a s : ℝ}

def penalty (d u : ℝ) := 11 / (64*d) + 2/u

theorem rate_penalty (hx : 0 < x) (hd : 0 < d) (hu : 0 < u) :
    -penalty d u < 1/x - 2/(x+d) - 2/(x+u) := by
  have a : -(11/(64*d)) < 1/x - 2/(x+d) := by
    field_simp
    linarith only [sq_nonneg (22*x-53*d),sq_pos_of_pos hd]
  have b : 2/(x+u) ≤ 2/u :=
    div_le_div_of_nonneg_left zero_le_two hu (le_add_of_nonneg_left hx.le)
  unfold penalty
  linarith only [a,b]

namespace Roots

variable (R : Roots) {P Q A B U V k : ℝ}

/-- The slope floor and the negative-rate estimate use the same root a. -/
theorem penalty_lt (hj : R.j < p) (hu : 0 ≤ U) (h : R.Station p A U) :
    -penalty (R.j - R.m) (R.j - R.a) < A := by
  have ha := R.ab.trans (R.bc.trans (R.cs.trans (R.sm.trans R.mj)))
  have hh := rate_penalty (sub_pos.mpr hj) (sub_pos.mpr R.mj) (sub_pos.mpr ha)
  simp only [sub_add_sub_cancel] at hh
  exact hh.trans (R.floor_at_a hj hu h)

theorem fine (hj : R.j < p) (hpq : p < q) (h : R.Station p A U) (g : R.Station q B V)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : V - U ≤ 3 * (q - p) / (p * q))
    (hp : 0 < P) (hq : 0 < Q) (hk : 0 < k)
    (hc : Q * (p - R.s) < P * (q - R.s))
    (he : Q = P + (q - p) * (P * A + (q - p) * k))
    (hf : P = Q - (q - p) * (Q * B - (q - p) * k)) :
    let z := 2 * charge p q R.m + 5 * charge p q R.a
    charge p q R.j < z + charge p q R.s ∨
      (B < 0 ∧ charge p q R.j < z + penalty (R.j - R.m) (R.j - R.a) ^ 2) := by
  let z := 2 * charge p q R.m + 5 * charge p q R.a
  have gen (M : ℝ) (hs : charge p q R.s ≤ M) (hm : A < 0 → B < 0 → A*B < M) :
      charge p q R.j < z + M := by
    have hb := both (M := M) (A := A) (B := B) (sub_pos.mpr hj)
      (sub_lt_sub_right hpq R.j) (sub_pos.mpr (R.sm.trans R.mj)) hp hq hk
    simp only [sub_add_sub_cancel,sub_sub_sub_cancel_right] at hb
    have drop := hb hc he hf hs hm
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hpq).le
    unfold z
    linarith only [drop,R.difference_at_a hj hpq h g hw]
  by_cases hb : 0 ≤ B
  · exact Or.inl (gen _ le_rfl (fun _ hB => False.elim ((not_lt.mpr hb) hB)))
  have ha := neg_lt.mp (R.penalty_lt hj hu h)
  have hb' := neg_lt.mp (R.penalty_lt (hj.trans hpq) hv g)
  have hB := lt_of_not_ge hb
  have he' : A*B < penalty (R.j - R.m) (R.j - R.a)^2 := by
    rw [sq,← neg_mul_neg A B]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ha.le hb' (neg_pos.mpr hB).le
      ((neg_pos.mpr hB).trans hb')
  rcases le_total (charge p q R.s) (penalty (R.j - R.m) (R.j - R.a)^2) with hm|hm
  · exact Or.inr ⟨hB,gen _ hm (fun _ _ => he')⟩
  exact Or.inl (gen _ le_rfl (fun _ _ => he'.trans_le hm))

end Roots
end
end SPR.N9.TerminalGap
