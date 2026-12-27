import SPR.N9.Chord12.Quotient

/-!
# A convex charge even when all four terminal roots coincide
-/
namespace SPR.N9.Chord12
noncomputable section

open SPR.N8
variable {a b c : ℝ} {f g : ℝ → ℝ}

variable {r m n : ℝ}

theorem right_cost (hr : 0 < r) (ha : r < a) (hab : a < b)
    (hbc : b < c) (hc : c < m) (hm : m < n) :
    0 ≤ bend a b c (fun t => first r t*((n-t)^3/(m-t))) := by
  have hh := Falling.first hr ha hab hbc
  have hg := Falling.gap hab hbc hc
  have hl := (hh.mul hg hab hbc)
  have hq := (hl.mul hg hab hbc).convex
  have hs := mul_nonneg (show 0 ≤ 3*(n-m) by have := sub_pos.mpr hm; positivity) hl.convex
  have ht := mul_nonneg (show 0 ≤ 3*(n-m)^2 by positivity) hh.convex
  have hu := mul_nonneg (pow_nonneg (sub_pos.mpr hm).le 3) (split_poles hr ha hab hbc hc)
  have e (t : ℝ) (ht : t < m) : first r t*((n-t)^3/(m-t)) =
      first r t*(m-t)*(m-t)+3*(n-m)*(first r t*(m-t))+
      3*(n-m)^2*first r t+(n-m)^3*(first r t/(m-t)) := by
    have := sub_pos.mpr ht
    field_simp
    ring
  simp only [bend] at hq hs ht hu ⊢
  rw [e _ (hab.trans (hbc.trans hc)),e _ hc,e _ (hbc.trans hc)]
  linear_combination hq + hs + ht + hu

def price (r m n u v w z t : ℝ) :=
  first r t*((u-t)*(v-t)*(w-t)*(z-t)/((m-t)*(n-t)))

theorem reduce (f g : ℝ → ℝ) (hab : a < b) (hbc : b < c) (hc : c < m)
    (e : ∀ t, t < m → f t = g t) (hg : 0 ≤ bend a b c g) :
    0 ≤ bend a b c f := by
  unfold bend
  rw [e _ hc,e _ (hbc.trans hc),e _ (hab.trans (hbc.trans hc))]
  exact hg

theorem both_same (hr : 0 < r) (ha : r < a) (hab : a < b)
    (hbc : b < c) (hc : c < m) (hm : m < n) :
    0 ≤ bend a b c (price r m n m m m m) ∧
    0 ≤ bend a b c (price r m n n n n n) := by
  have hh := Falling.first hr ha hab hbc
  have hg := Falling.gap hab hbc hc
  have hq := Falling.quotient hab hbc hc hm
  constructor
  · refine reduce _ _ hab hbc hc ?_ ((hh.mul hg hab hbc).mul hq hab hbc).convex
    intro t ht
    have := sub_pos.mpr ht
    unfold price
    field_simp
  refine reduce _ _ hab hbc hc ?_ (right_cost hr ha hab hbc hc hm)
  intro t ht
  have := sub_pos.mpr (ht.trans hm)
  unfold price
  field_simp

end
end SPR.N9.Chord12
