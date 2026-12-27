import SPR.N8.Price44.Theta
import SPR.N8.Price44.Endpoints

/-!
# The cubic test with a proposed upper bound on the combined slope
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

variable {A : Model} {c : Cell} (C : Bounds A c)

include C

def hiJ (c : Cell) := 1-2*v c/3
def loJ (c : Cell) := 1-2*V c/3

theorem jH : Hi (hiJ c) A.j :=
  h1.sub ((l2.mul (vl C)).div h3 (by norm_num)) (by linarith only [A.vm])

theorem jL : Lo (loJ c) A.j :=
  l1.sub ((h2.mul (vh C)).div l3 (by norm_num)) (by linarith only [A.vm])

omit C in
theorem jCap (c : Cell) (hd : 0 < (hiJ c).d) : val (hiJ c) ≤ 1 := by
  rw [val,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (show 1*(1*(v c).d*3)-(2*(v c).n*1*1) ≤ 1*(1*(v c).d*3)
    from Nat.sub_le _ _)

def endJ (c : Cell) (p : Fr) :=
  if (2 * p : Fr).le 3 then hiJ c else loJ c

theorem top (E : Inputs A) {p : Fr} (hd : 0 < p.d) (hp : val p < A.P) :
    Hi (2 + endJ c p - (1 + endJ c p) * (2 * p / 3)) A.left := by
  let q := endJ c p
  by_cases hv : 0 < q.d
  · have he := exactVal q hv
    have hx := (exactVal p hd).1
    have h₀ := (h2.add he.2).clip ((l1.add he.1).mul ((l2.mul hx).div h3 (by norm_num)))
    refine h₀.weaken E.sign.le (le_max_of_le_right ?_)
    have hs : (val q-A.j)*(3-2*val p) ≥ 0 := by
      unfold q endJ
      split
      · next h =>
          have hz : 2*val p ≤ 3 := (h2.mul (exactVal p hd).2).check l3
            (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.mul_pos
              (show 0 < 1*p.d by simpa using hd) zero_lt_one),h⟩)
          exact mul_nonneg (sub_nonneg.mpr (above (jH C) (by simpa [q,endJ,h] using hv)))
            (sub_nonneg.mpr hz)
      · next h =>
          have hf : 0 < (loJ c).d := by simpa [q,endJ,h] using hv
          change ¬ decide (2*p.n*1 ≤ 3*(1*p.d)) = true at h
          simp only [one_mul,mul_one,decide_eq_true_eq,not_le] at h
          have hz : 3 ≤ 2*val p := by
            rw [val,← mul_div_assoc,le_div_iff₀ (by positivity)]
            exact_mod_cast h.le
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (below (jL C) hf))
            (sub_nonpos.mpr hz)
    unfold Model.left
    linarith only [hs,mul_pos (add_pos zero_lt_one A.ap) (sub_pos.mpr hp)]
  · apply vacuous E.sign.le
    change 1*q.d*_ = 0
    rw [Nat.eq_zero_of_le_zero (le_of_not_gt hv),mul_zero,zero_mul]

end Test

end
end SPR.N8.Price44
