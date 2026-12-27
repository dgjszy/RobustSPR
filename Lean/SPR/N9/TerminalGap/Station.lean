import Mathlib.Tactic

/-!
# Two rates sampled from the same factored spectrum

The two early costs b and the zero-origin cost are charged to c,d,s.
Keep both distances to m. This comparison uses only the order.
-/
namespace SPR.N9.TerminalGap
noncomputable section

structure Roots where
  a : ℝ
  b : ℝ
  c : ℝ
  s : ℝ
  d : ℝ
  m : ℝ
  j : ℝ
  pa : 0 < a
  ab : a < b
  bc : b < c
  cs : c < s
  sd : s < d
  dm : d < m
  mj : m < j

def invAt (t z : ℝ) := 1/(t-z)
def charge (p q z : ℝ) := 1/((p-z)*(q-z))

variable {p q z t : ℝ}

theorem left {u v : ℝ} (hu : u < v) (hv : v < p) : invAt p u < invAt p v :=
  one_div_lt_one_div_of_lt (sub_pos.mpr hv) (sub_lt_sub_left hu p)

theorem cost_lt {u v : ℝ} (hu : u < v) (hv : v < p) (hpq : p < q) :
    charge p q u < charge p q v := by
  have a := sub_pos.mpr hv
  have b := sub_pos.mpr (hv.trans hpq)
  apply one_div_lt_one_div_of_lt (mul_pos a b)
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_left hu p) b).trans
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hu q) (a.trans (sub_lt_sub_left hu p)))

theorem variation (hz : z < p) (hpq : p < q) :
    invAt p z - invAt q z = (q-p) * charge p q z := by
  have h := sub_pos.mpr hz
  have hh := sub_pos.mpr (hz.trans hpq)
  unfold invAt charge
  field_simp
  ring

namespace Roots
variable (R : Roots) {A B U V : ℝ}

def Station (t A U : ℝ) : Prop :=
  2 * (invAt t R.a + invAt t R.b + invAt t R.m) + A =
    invAt t R.c + invAt t R.d + invAt t R.j + U

theorem sm : R.s < R.m := R.sd.trans R.dm
theorem ps : 0 < R.s := R.pa.trans (R.ab.trans (R.bc.trans R.cs))

theorem floor_at_a (ht : R.j < t) (hu : 0 ≤ U) (h : R.Station t A U) :
    1/(t-R.j) - 2/(t-R.m) - 2/(t-R.a) < A := by
  have b := left R.bc (R.cs.trans (R.sm.trans (R.mj.trans ht)))
  have c := left (R.bc.trans (R.cs.trans R.sd)) (R.dm.trans (R.mj.trans ht))
  unfold Station at h
  unfold invAt at h b c
  simp only [div_eq_mul_inv] at h b c ⊢
  linarith only [b,c,h,hu]

theorem floor (ht : R.j < t) (hu : 0 ≤ U) (h : R.Station t A U) :
    1/(t-R.j) - 2/(t-R.m) - 2/(t-R.s) < A := by
  have u := left (R.ab.trans (R.bc.trans R.cs)) (R.sm.trans (R.mj.trans ht))
  have g := R.floor_at_a ht hu h
  unfold invAt at u
  simp only [div_eq_mul_inv] at g u ⊢
  linarith only [g,u]

theorem difference_at_a (hj : R.j < p) (hpq : p < q) (h : R.Station p A U)
    (g : R.Station q B V) (hw : V - U ≤ 3 * (q - p) / (p * q)) :
    (q-p) * charge p q R.j < (q-p) * (2 * charge p q R.m + 5 * charge p q R.a) +
      (A-B) := by
  have hm := R.mj.trans hj
  have hd := R.dm.trans hm
  have hs := R.sd.trans hd
  have hc := R.cs.trans hs
  have hb := R.bc.trans hc
  have ha := R.ab.trans hb
  have f := mul_lt_mul_of_pos_left (cost_lt R.bc hc hpq) (sub_pos.mpr hpq)
  have r := mul_lt_mul_of_pos_left (cost_lt (R.bc.trans (R.cs.trans R.sd)) hd hpq)
    (sub_pos.mpr hpq)
  have l := mul_lt_mul_of_pos_left (cost_lt R.pa ha hpq) (sub_pos.mpr hpq)
  have w : V-U ≤ 3*(q-p)*charge p q 0 := by
    simpa only [charge,sub_zero,mul_one_div] using hw
  unfold Station at h g
  linarith only [h,g,f,r,l,w,variation ha hpq,variation hb hpq,variation hm hpq,
    variation hc hpq,variation hd hpq,variation hj hpq]

theorem difference (hj : R.j < p) (hpq : p < q) (h : R.Station p A U)
    (g : R.Station q B V) (hw : V - U ≤ 3 * (q - p) / (p * q)) :
    (q-p) * charge p q R.j < (q-p) * (2 * charge p q R.m + 5 * charge p q R.s) +
      (A-B) := by
  have e := mul_lt_mul_of_pos_left (cost_lt (R.ab.trans (R.bc.trans R.cs))
    (R.sm.trans (R.mj.trans hj)) hpq) (sub_pos.mpr hpq)
  linarith only [R.difference_at_a hj hpq h g hw,e]

end Roots
end
end SPR.N9.TerminalGap
