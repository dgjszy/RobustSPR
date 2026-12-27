import Mathlib.Tactic

/-!
# Four affine factors at the two weak cubic roots

The two true early roots cost at least the first contact and first
weak cubic root. The same third and fourth roots must straddle the
upper triple's last site and the penultimate site, respectively.
-/
namespace SPR.N9.TrueGain
noncomputable section

variable {a b c d m j p r s u v k : ℝ}

def amount (a c m d j : ℝ) := (j-a)/(d-a) * ((j-c)/(d-c)) * ((j-m)/(m-d))

theorem left (ha : a < r) (hr : r < d) (hd : d < j) :
    (j-a)/(d-a) < (j-r)/(d-r) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (ha.trans hr)) (sub_pos.mpr hr)]
  linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hd)]

theorem middle (hd : d < u) (hu : u < m) (hm : m < j) :
    (j-m)/(m-d) < (j-u)/(u-d) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hd.trans hu)) (sub_pos.mpr hd)]
  linarith only [mul_pos (sub_pos.mpr hu) (sub_pos.mpr (hd.trans (hu.trans hm)))]

theorem right (hd : d < j) (hj : j < p) (hp : p < v) :
    (p-j)/(p-d) < (v-j)/(v-d) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hd.trans hj)) (sub_pos.mpr (hd.trans (hj.trans hp)))]
  linarith only [mul_pos (sub_pos.mpr hd) (sub_pos.mpr hp)]

def eval (k r s u v t : ℝ) := k*((t-r)*(t-s)*(t-u)*(t-v))

theorem price (hk : 0 < k) (ha : a < r) (hr : r < c) (hc : c < s) (hs : s < d)
    (hd : d < u) (hu : u < m) (hm : m < j) (hj : j < p) (hp : p < v) :
    0 < eval k r s u v d ∧
    amount a c m d j * eval k r s u v d * ((p-j)/(p-d)) < -eval k r s u v j := by
  have dj := hd.trans (hu.trans hm)
  have rd := hr.trans (hc.trans hs)
  have aj := sub_pos.mpr ((ha.trans rd).trans dj)
  have ad := sub_pos.mpr (ha.trans rd)
  have sd := sub_pos.mpr hs
  have cd := sub_pos.mpr (hc.trans hs)
  have cj := sub_pos.mpr ((hc.trans hs).trans dj)
  have mj := sub_pos.mpr hm
  have md := sub_pos.mpr (hd.trans hu)
  have pj := sub_pos.mpr hj
  have pd := sub_pos.mpr (dj.trans hj)
  have rd' := sub_pos.mpr rd
  have ud := sub_pos.mpr hd
  have vd := sub_pos.mpr (dj.trans (hj.trans hp))
  have e : 0 < eval k r s u v d := by
    unfold eval
    rw [← neg_sub u d,← neg_sub v d,show ∀ x y z : ℝ, x * -y * -z = x*y*z by intros; ring]
    positivity
  have e₁ := left ha rd dj
  have e₂ := left hc hs dj
  have e₃ := middle hd hu hm
  have e₄ := right dj hj hp
  have l : amount a c m d j * ((p-j)/(p-d)) <
      (j-r)/(d-r) * ((j-s)/(d-s)) * ((j-u)/(u-d)) * ((v-j)/(v-d)) := by
    unfold amount
    gcongr
  refine ⟨e,?_⟩
  rw [mul_right_comm]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right l e)
  unfold eval
  field_simp
  ring

end
end SPR.N9.TrueGain
