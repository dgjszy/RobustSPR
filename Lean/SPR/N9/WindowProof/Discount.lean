import SPR.N9.WindowProof.Inverse

/-!
# Lower bounds for the low - root ratio

The pole estimate improves both G and the upper bound for t.
The other two estimates come from the same positive demand q.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}
variable {u : WindowCalc.High}
variable {l : WindowCalc.Low}

theorem pair_le (f : Ready c v) (hu : Higher u v) : val (pair c u) ≤ v.pair :=
  lower_at f.y.le hu.n

theorem discount_le (f : Ready c v) (h : Laws v) (hu : Higher u v)
    (hl : Lower l v) :
    val (discount c u l) ≤ 1 ∧ val (discount c u l) * (1 - W₁ v) ≤ 1 - v.t := by
  have hs := mul_nonneg v.dp.le v.Sp
  have he := lower_of_pair (pair_le f hu) (prod_upper f.D (save_upper f hu hl) v.Sp) hs
  have hd := add_pos_of_pos_of_nonneg v.pairp hs
  refine ⟨he.trans ((div_le_one hd).mpr (le_add_of_nonneg_right hs)),?_⟩
  refine (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr
    ((W₁_le v).trans v.Wu.le))).trans ?_
  have ht := arc h
  rw [← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ v.pairp] at ht
  rw [div_mul_eq_mul_div,div_le_iff₀ hd]
  linarith only [ht]

theorem discount_G (f : Ready c v) (h : Laws v) (hu : Higher u v)
    (hl : Lower l v) : val (discount c u l) ≤ min 1 v.G := by
  obtain ⟨ha,hb⟩ := discount_le f h hu hl
  refine le_min ha (le_of_mul_le_mul_right ?_ (sub_pos.mpr v.Wu))
  rw [mul_comm v.G,v.gt]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (W₁_le v) _) (nn _)).trans hb

theorem price_G {a d : ℕ} {x y : ℝ} (ha : val a ≤ x) (hd : y ≤ val d)
    (hx : 0 < x) (hy : 0 ≤ y) (he : v.q * x ≤ y) : val (share a d) ≤ min 1 v.G := by
  have hp := add_pos_of_pos_of_nonneg hx hy
  have ht := v.demand
  have hw := sub_pos.mpr v.Wu
  refine (lower_of_pair ha hd hy).trans (le_min
    ((div_le_one hp).mpr (le_add_of_nonneg_right hy)) ?_)
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ hw
  have hu := mul_le_mul_of_nonneg_left he (sub_pos.mpr v.tu).le
  linarith only [mul_le_mul_of_nonneg_right ht hx.le,hu,
    congrArg (fun g => g * (x + y)) v.gt]

theorem price_terms (f : Ready c v) (w : Valid s v) (h : Laws v)
    (hu : Higher u v) (hl : Lower l v) :
    val (hi (share (mulD u.price c.p) scale)
      (share (mulD u.price (massX c s u)) (budget c u l))) ≤ min 1 v.G := by
  apply lower_hi
  · exact price_G (prod_lower hu.price f.p.le) unit.ge (mul_pos v.θp v.Pp) zero_le_one
      (by rw [← mul_assoc]; exact h.free.capped.le)
  · apply price_G (prod_lower hu.price (nx_le f h w hu.n)) (q_upper f h hu hl)
      (mul_pos v.θp (mul_pos v.Np v.xp))
    · exact mul_nonneg (mul_nonneg v.qp v.θp.le) (mul_pos v.Np v.xp).le
    rw [← mul_assoc]
    exact le_rfl

theorem t_top (f : Ready c v) (w : Valid s v) (h : Laws v)
    (hu : Higher u v) (hl : Lower l v) {g : ℕ} (hg : val g ≤ min 1 v.G) :
    v.t ≤ val (nextT c s u l g) := by
  apply upper_lo w.T
  apply upper_lo
  · have ht := prod_lower (diff_lower unit.le hl.W v.Wu.le) (le_min_iff.mp hg).2
    rw [v.gt] at ht
    exact le_trans (by linarith : v.t ≤ 1 - (1 - v.t)) (diff_upper unit.ge ht)
  · have he := diff_lower unit.le hl.Wdisc ((W₁_le v).trans v.Wu.le)
    have hx := (discount_le f h hu hl).2
    rw [mul_comm] at hx
    have ht := (prod_lower he (le_refl (val (discount c u l)))).trans hx
    exact le_trans (by linarith : v.t ≤ 1 - (1 - v.t)) (diff_upper unit.ge ht)

end SPR.N9.WindowProof
end
