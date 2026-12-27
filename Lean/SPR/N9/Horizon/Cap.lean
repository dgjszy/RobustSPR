import SPR.N9.Horizon.Line

/-!
# The two late prices give the center cap using just the first five rows
-/

namespace SPR.N9.Horizon

noncomputable section

open Polynomial SPR.N8.Head

variable {r a b c l j z A n u α : ℝ} {p : ℝ[X]}

/-- The same affine slope is used twice, through c and through b. -/
theorem cap (hd : p.natDegree ≤ 5) (ht : 0 ≤ p.coeff 5)
    (pr : 0 ≤ p.eval r) (pl : 0 ≤ p.eval l)
    (ha : r < a) (hb : a < b) (hc : b < c) (hn : c < n) (hl : n < l) (hj : n < j)
    (hz : l < z) (hjz : j < z) (hα : a < α) (hu : c < u) (hp : 0 < A)
    (early : value p r l j a * (u - a) < value p r l j b * (u - b))
    (pn : value p r l j n < A * (n - α)) (pz : value p r l j z < A * (z - α)) :
    value p r l j c < A*((u-a)+(c-b)) := by
  by_contra! h
  have hlc : A*(c-α) < value p r l j c := lt_of_lt_of_le
    (mul_lt_mul_of_pos_left (by linarith only [hu,hc,hα]) hp) h
  have eb := push hd ht pr pl (ha.trans hb) hc hn hl hj hz hjz
    (A := A) (B := value p r l j c-A*c) (by ring)
    (by linarith only [pn,hlc]) (by linarith only [pz,hlc])
  have ea := push hd ht pr pl ha hb hc (hn.trans hl) (hn.trans hj) hz hjz
    (A := A) (B := value p r l j b-A*b) (by ring)
    (by linarith only [eb]) (by linarith only [pz,hlc,eb])
  have hp' : A*(u-a) < value p r l j b := by linarith only [h,eb]
  linarith only [early,mul_lt_mul_of_pos_right ea (sub_pos.mpr (hb.trans (hc.trans hu))),
    mul_lt_mul_of_pos_right hp' (sub_pos.mpr hb)]

end
end SPR.N9.Horizon

