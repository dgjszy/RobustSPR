import SPR.N8.Dyadic.Interval

/-!
# A signed affine upper estimate for a positive quantity
-/

namespace SPR.N8.Dyadic

noncomputable section

variable {m M a b c : ℕ} {u x y z r : ℝ}

theorem hinge_bound (hl : Lo m u) (hu : Hi M u) (hx : Hi a x) (hy : Lo b y)
    (hp : 0 ≤ 4 + u * (x - y)) : Hi (hinge m M a b) (4 + u * (x - y)) := by
  have hf : val (4 * unit) = 4 := by simp
  have hs := mul_le_mul_of_nonneg_left (sub_le_sub hx.le hy.le) hu.nn
  unfold hinge
  refine ⟨hp, ?_⟩
  split
  · rename_i he
    rw [vadd, hf]
    apply add_le_add_right
    apply hs.trans
    rw [← vsub he]
    exact (mul_le_mul_of_nonneg_right hu.le (nn _)).trans (ceil_prod _ _)
  · rename_i he
    apply le_trans _ (vsub_ge _ _)
    rw [hf]
    have ht := (floor_prod m (b - a)).trans (mul_le_mul_of_nonneg_right hl.le (nn _))
    rw [vsub (Nat.le_of_not_ge he)] at ht
    linarith only [hs, ht]

theorem signed_bound (hl : Lo m u) (hu : Hi M u) (hx : Hi a x) (hy : Lo b y)
    (hz : Lo c z) (hr : 0 ≤ r) (he : r ≤ 4 + u * (x - y) - z) :
    Hi (hinge m M a b - c) r := by
  have hp := sub_nonneg.mp (hr.trans he)
  have hh := hinge_bound hl hu hx hy (hz.nn.trans hp)
  exact (hh.sub hz hp).to hr he

end
end SPR.N8.Dyadic
