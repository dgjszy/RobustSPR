import SPR.N9.RatioCost.Mono
import SPR.N9.RatioCost.Interpolate

/-!
# Secant cost for an arbitrary nonnegative quartic width
-/
namespace SPR.N9.RatioCost
noncomputable section

namespace Chart
variable (C : Chart)

variable {B H k t : ℝ}

theorem first {x : ℝ} (hb : B ≤ 1) (hh : H ≤ 1) (hx : 0 < x) (hx' : x < 1) :
    0 < C.model B H x := div_pos (pow_pos (C.rpos hx) 4) (pos_prod hb hh hx hx')

/-- Model obtained by replacing k,t by the upper bounds B,H and taking degree four. -/
def cap (hB : 0 ≤ B) (hB' : B ≤ 1) (hH : 0 ≤ H) (hH' : H ≤ 1) : Cap where
  b := C.b
  p := C.p
  X := C.model B H C.b
  Y := C.model B H C.p
  bp := C.bp
  lt := C.lt
  p1 := C.p1
  xp := C.first hB' hH' C.bp C.b1
  empty := by
    have h := C.mono le_rfl hB hB' le_rfl hH hH' (Nat.zero_le 4)
    simpa only [term,pow_zero,prod,line,zero_mul,sub_zero,mul_one] using h

def read (w : ℕ → ℝ) (k t x : ℝ) := ∑ j ∈ Finset.range 5, w j * C.term k t j x

theorem zero (w : ℕ → ℝ) (k t : ℝ) :
    C.read w k t 0 = ∑ j ∈ Finset.range 5, w j := by
  simp [read,term,prod,rise,line]

theorem estimate (hk : 0 ≤ k) (hk' : k ≤ B) (hB : B ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ H) (hH : H ≤ 1)
    {w : ℕ → ℝ} (hw : ∀ j < 5, 0 ≤ w j) :
    Below (C.model B H C.b) (C.model B H C.p)
      (C.read w k t 0) (C.read w k t C.b) (C.read w k t C.p) := by
  rw [C.zero]
  exact Below.sum _ w (fun j => C.term k t j C.b) (fun j => C.term k t j C.p)
    (fun j hj => hw j (Finset.mem_range.mp hj))
    (fun j hj => C.mono hk hk' hB ht ht' hH (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

end Chart

end
end SPR.N9.RatioCost
