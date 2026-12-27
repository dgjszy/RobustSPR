import SPR.N9.FreeDomain.Shape

/-!
# The four near versus far alternatives on the physical parameters
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open FreeTable FreeDomain

def Enough := V.z * V.δ ≤ V.width * (V.Ω - 1) * V.f V.m

structure Region (q : Zone) : Prop where
  band : Band V.width V.a q
  large : q.full → V.Enough

/-- The two narrower ranges meet at C=3 / 2. -/
def Split :=
  (1 ≤ V.width ∧ V.Enough) ∨
    (13 / 20 ≤ V.width ∧ V.width < 6 / 5 ∧ V.a < 1 / 8) ∨
    (6 / 5 ≤ V.width ∧ V.width < 3 / 2 ∧ V.a < 1 / 4) ∨
    (3 / 2 ≤ V.width ∧ V.width < 9 / 4 ∧ V.a < 1 / 3)

theorem regions (h : V.Split) : ∃ q, V.Region q := by
  rcases h with ⟨h₁,h₂⟩ | ha | hb | hc
  · rcases lt_or_ge V.width (9 / 4) with hs | hs
    · exact ⟨.small,⟨h₁,hs⟩,fun _ => h₂⟩
    exact ⟨.large,hs,fun _ => h₂⟩
  · exact ⟨.short,ha,by simp [Zone.full]⟩
  · exact ⟨.middle,Or.inl hb,by simp [Zone.full]⟩
  exact ⟨.middle,Or.inr hc,by simp [Zone.full]⟩

theorem f_mono {T : ℝ} (ht : V.m ≤ T) : V.f V.m ≤ V.f T :=
  bid_mono one_pos (V.oneK.trans V.kn) V.mp V.mp.le ht one_pos

private theorem bid_two_thirds {z m : ℝ} (hz : 0 < z) (hm : 0 < m) (hu : m < 1) :
    2 / 3 < bid 1 (z + 1) m m 1 := by
  have hn : 1 < z + 1 := by linarith
  apply lt_of_mul_lt_mul_left _ (bottom_pos hn hm hm.le one_pos).le
  rw [quote hn hm hm.le one_pos]
  have h₂ : m ^ 3 ≤ m ^ 2 := pow_le_pow_of_le_one hm.le hu.le (by decide)
  have h₃ : m ^ 4 ≤ m ^ 2 := pow_le_pow_of_le_one hm.le hu.le (by decide)
  unfold bottom FreeTable.base den
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₂ hz.le,hz,hm,
    sq_nonneg z,sq_nonneg m,mul_pos hm hz,
    mul_pos (sq_pos_of_pos hm) hz,mul_pos hm (sq_pos_of_pos hz),
    mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos hz),pow_pos hz 3,
    mul_pos hm (pow_pos hz 3)]

theorem f_min {T : ℝ} (ht : V.m ≤ T) : 2 / 3 < V.f T := by
  have h := bid_two_thirds V.z_pos V.mp V.m1
  rw [sub_add_cancel] at h
  exact h.trans_le (V.f_mono ht)

def partX (T : ℝ) := V.f T * (V.Ω - 1) / V.Ω

theorem part_pos {T : ℝ} (ht : V.m ≤ T) : 0 < V.partX T :=
  div_pos (mul_pos (lt_trans (by norm_num) (V.f_min ht)) (sub_pos.mpr V.Ω1)) V.Ωp


end SPR.N9.FreeRate.View
end
