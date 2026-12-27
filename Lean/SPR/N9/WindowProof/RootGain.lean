import SPR.N9.WindowProof.Energy

/-!
# True - root gain inequalities

For the second gain bound the ordinary odd width controls the shift of
the low root. We use the bound only after the lower endpoint for k has
passed the upper endpoint for P.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}

theorem left_gain (f : Ready c v) (h : Laws v) (w : Valid s v) :
    val (mulD (complement c.R c.h) (divD (c.h - c.P)
      (c.h - hi c.r (minus (scale + c.e) (mulD c.x s.b))))) ≤ v.μ := by
  have hr := residual f.R f.h ((div_le_one v.hp).mpr (v.Ru.trans v.hl).le)
  have hp := v.Pu.le.trans f.oneH
  have he := lower_hi (f.r.trans v.Rη).le (eta_le f h w)
  have ha := v.ηe.trans v.eP
  have hb := sub_pos.mpr (ha.trans_le hp)
  have ht := ratio_lower (diff_lower (le_refl (val c.h)) f.P hp)
    (diff_upper (le_refl (val c.h)) he) hb
  have hd := sub_pos.mpr (ha.trans (v.Pu.trans v.hl))
  have hu : (val c.h - v.P) / (val c.h - v.η) ≤ (v.h - v.P) / (v.h - v.η) := by
    rw [div_le_div_iff₀ hb hd]
    linarith only [mul_nonneg (sub_nonneg.mpr f.h) (sub_pos.mpr ha).le]
  refine (prod_lower hr (ht.trans hu)).trans ?_
  have hh := v.hp
  rw [one_sub_div hh.ne',div_mul_div_comm,div_le_iff₀ (mul_pos hh hd)]
  linarith only [h.gain.left]

theorem shift (h : Laws v) :
    (v.e - v.η) / (v.k - v.P) ≤ (v.K - 1) / (v.K - 1 + (v.k - v.e)) := by
  have ha := sub_pos.mpr v.kl
  have hb := sub_pos.mpr (v.Pu.trans v.kl)
  have hc := add_pos ha (sub_pos.mpr (v.eu.trans v.oneI))
  have hd := add_pos (sub_pos.mpr v.KL) (sub_pos.mpr (v.eu.trans v.kl))
  apply le_trans (b := (v.I - 1) / (v.k - 1 + (v.I - v.e)))
  · rw [div_le_div_iff₀ hb hc]
    linarith only [h.width.close, mul_pos (sub_pos.mpr v.oneI) (sub_pos.mpr v.Pu)]
  rw [div_le_div_iff₀ hc hd]
  linarith only [mul_pos (sub_pos.mpr v.IK) (sub_pos.mpr (v.eu.trans v.kl))]

theorem shift_bound (f : Ready c v) (h : Laws v) (w : Valid s v)
    {k : ℕ} (hk : val k ≤ v.k) :
    let z := mulD c.x s.b
    (v.e - v.η) / (v.k - v.P) ≤ val (divU (scale - z) (scale - z + mulD (k - c.E) z)) := by
  let z := mulD c.x s.b
  have hz : val z ≤ 1 / v.K := inverse f w
  have hu := hz.trans_lt ((one_div_lt_one_div_of_lt zero_lt_one v.KL).trans_eq (one_div_one))
  have hx := sub_pos.mpr hu
  have ha : 0 < val (scale - z) := hx.trans_le (diff_upper unit.ge le_rfl)
  have hd := diff_lower hk f.E (v.eu.trans v.kl).le
  have hm := prod_lower hd hz
  have hg := add_pos_of_pos_of_nonneg ha (nn (mulD (k - c.E) z))
  have hi := add_pos (sub_pos.mpr v.KL) (sub_pos.mpr (v.eu.trans v.kl))
  refine (shift h).trans (le_trans ?_ (div_upper (scale - z) (b := scale - z + mulD (k - c.E) z)
    (by rw [sum]; exact hg)))
  rw [sum,div_le_div_iff₀ hi hg]
  have h₁ : val (mulD (k - c.E) z) * v.K ≤ v.k - v.e := by
    rw [mul_one_div] at hm
    exact (le_div_iff₀ v.Kp).mp hm
  have h₂ : v.K - 1 ≤ val (scale - z) * v.K := by
    have hs := diff_upper unit.ge hz
    rw [one_sub_div v.Kp.ne'] at hs
    exact (div_le_iff₀ v.Kp).mp hs
  apply le_of_mul_le_mul_right _ v.Kp
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr v.KL).le,
    mul_le_mul_of_nonneg_left h₂ (sub_pos.mpr (v.eu.trans v.kl)).le]

theorem right_gain (f : Ready c v) (h : Laws v) (w : Valid s v)
    {k : ℕ} (hk : val k ≤ v.k) (hp : c.P < k) :
    let z := mulD c.x s.b
    let δ := divU (scale - z) (scale - z + mulD (k - c.E) z)
    val (divD (complement c.R k) (scale + δ + divU (c.P - c.e) (k - c.P))) ≤ v.μ := by
  have hr := residual f.R hk ((div_le_one v.kp).mpr (v.Ru.trans v.kl).le)
  have hd := sub_pos.mpr (v.Pu.trans v.kl)
  have hn := ratio_upper (diff_upper f.P f.e.le) (diff_lower hk f.P (sub_pos.mp hd).le)
    (positive.mpr (Nat.sub_pos_of_lt hp))
  have hs := addU (addU unit.ge (shift_bound f h w hk)) hn
  have hy : 1 + (v.e - v.η) / (v.k - v.P) + (v.P - v.e) / (v.k - v.P) = (v.k - v.η) / (v.k - v.P) := by
    field_simp
    ring
  rw [hy] at hs
  have hx := sub_pos.mpr ((v.ηe.trans v.eP).trans (v.Pu.trans v.kl))
  refine (ratio_lower hr hs (div_pos hx hd)).trans ?_
  rw [one_sub_div v.kp.ne',div_div_eq_mul_div,div_mul_eq_mul_div,div_div,
    div_le_iff₀ (mul_pos v.kp hx)]
  linarith only [h.gain.right]

theorem gain_le (f : Ready c v) (h : Laws v) (w : Valid s v) :
    val (gain c s) ≤ v.μ := by
  have hm := lower_hi (lower_hi (lower_hi w.m (square_gain f h w)) (two_gain f h w))
    (left_gain f h w)
  unfold gain
  dsimp only
  split
  · rename_i hp
    rw [Nat.blt_eq] at hp
    have hk := lower_hi (f.h.trans v.hk.le)
      ((addL unit.le (mass_le f h w)).trans h.width.space.le)
    exact lower_hi hm (right_gain f h w hk hp)
  exact hm

end SPR.N9.WindowProof
end
