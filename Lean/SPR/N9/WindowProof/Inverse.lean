import SPR.N9.WindowProof.Save

/-!
# Improving b by the fifth reading

The arc and the square can each bound n from above. When a demand
rounds to zero we keep the previous b and infer nothing extra.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}
variable {u : WindowCalc.High}
variable {l : WindowCalc.Low}

theorem demand_le (f : Ready c v) (w : Valid s v) (h : Laws v)
    (hu : Higher u v) (hl : Lower l v) : val (demand c s u l) ≤ weight v := by
  have he : val (divD (l.t - l.W) (scale - l.t)) ≤ v.q := by
    apply down v.qp
    apply clip (mul_nonneg v.qp (nn _))
    have ha := diff_upper unit.ge hl.t
    linarith only [hl.t,hl.W,v.demand,mul_le_mul_of_nonneg_left ha v.qp]
  rw [weight,mul_comm v.q]
  exact prod_lower (prod_lower hu.price he) (nx_le f h w hu.n)

theorem demand_ok (f : Ready c v) (w : Valid s v) (h : Laws v)
    (hu : Higher u v) (hl : Lower l v) :
    Nat.ble (demand c s u l) (maxV c l) = true :=
  fit ((demand_le f w h hu hl).trans ((weight_le h).trans
    (mul_le_of_le_one_right v.Vp.le v.Su))) (maxV_le f hl)

theorem need_le (h : Laws v) (hl : Lower l v) :
    val (need l) ≤ v.d * v.S / v.pair := by
  have hn := div_nonneg (mul_nonneg v.dp.le v.Sp) v.pairp.le
  apply down hn
  apply clip (mul_nonneg hn (nn _))
  have ha := diff_upper unit.ge hl.t
  linarith only [hl.t,hl.Wdisc,arc h,mul_le_mul_of_nonneg_left ha hn]

theorem back_pair (f : Ready c v) (h : Laws v) (hl : Lower l v) :
    val (share (need l) (costU c.D (mulD (need l) c.y))) ≤ v.b := by
  have he := ((le_div_iff₀ v.pairp).mp (need_le h hl)).trans
    (mul_le_of_le_one_right v.dp.le v.Su)
  have hp := pair_back (nn (need l)) v.np.le
    (show val (need l) * (Real.sqrt v.y + Real.sqrt v.n)^2 ≤ v.d from he)
  have ha := prod_lower (le_refl (val (need l))) f.y.le
  exact (lower_of_pair le_rfl (cost_at f.D ha) (PeakReserve.nonneg _ _)).trans
    (v.lower_b (nn _) (PeakReserve.nonneg _ _) hp)

theorem active (h : Laws v) (hl : Lower l v) (ha : 0 < need l) :
    v.y * v.n ≤ v.V * (1 - v.x) := by
  have hp := (positive.mpr ha).trans_le (need_le h hl)
  have hs : 0 < v.S := by
    by_contra! he
    exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos v.dp.le he) v.pairp.le)
  rw [scaled_saving] at hs
  have hm := (lt_max_iff.mp hs).resolve_left (lt_irrefl _)
  exact ((div_lt_one (mul_pos v.Vp (sub_pos.mpr v.xu))).mp (sub_pos.mp hm)).le

theorem arcBound (f : Ready c v) (w : Valid s v) (h : Laws v) (hl : Lower l v) :
    val (arcB c s l) ≤ v.b := by
  dsimp only [arcB]
  split
  · exact w.b
  rename_i hn
  have hp : 0 < need l := Nat.pos_of_ne_zero (by simpa using hn)
  have hv := sub_pos.mpr v.xu
  have ht := prod_upper (maxV_le f hl) (diff_upper unit.ge f.x.le) hv.le
  exact lower_hi w.b (lower_hi (back_pair f h hl)
    ((lower_of_pair f.y.le ht (mul_pos v.Vp hv).le).trans
      (v.lower_b v.yp.le (mul_pos v.Vp hv).le (active h hl hp))))

theorem nextB_le (f : Ready c v) (w : Valid s v) (h : Laws v) (hu : Higher u v)
    (hl : Lower l v) : val (nextB c s u l) ≤ v.b := by
  dsimp only [nextB]
  split
  · exact arcBound f w h hl
  rename_i hn
  have hp : 0 < val (demand c s u l) := positive.mpr (Nat.pos_of_ne_zero (by simpa using hn))
  have hn := (mul_le_mul_of_nonneg_right (demand_le f w h hu hl) v.Vp.le).trans
    (weight_sq h)
  have ha := reverse_bound v.Vp (maxV_le f hl) hp (mul_pos v.yp v.np).le hn
  have he := mul_upper (maxV c l) (maxV c l)
  rw [← sq] at he
  have hd := cost_at he (mul_lower (demand c s u l) (maxV c l))
  exact lower_hi (arcBound f w h hl)
    ((lower_of_pair f.y.le hd (PeakReserve.nonneg _ _)).trans
      (v.lower_b v.yp.le (PeakReserve.nonneg _ _) ha))

end SPR.N9.WindowProof
end
