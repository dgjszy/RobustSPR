import SPR.N9.WindowProof.Trim
import SPR.N9.WindowProof.Factors

/-!
# Bounds at entry to an iteration

All coordinates are bounded at the same point v. In particular each
new mass and fee is a lower bound for the original mass and fee.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}

/-- Invariant of the iterative calculation. -/
structure Valid (s : State) (v : Data9) : Prop where
  n : val s.n ≤ v.n
  b : val s.b ≤ v.b
  m : val s.m ≤ v.μ
  F : val s.F ≤ v.F
  a : val s.a ≤ v.a
  sm : val s.sm ≤ v.s
  c : v.c ≤ val s.c
  w : v.U ≤ val s.w
  wu : val s.w ≤ 1
  t : val s.t ≤ v.t
  g : val s.g ≤ min 1 v.G
  sMax : v.s ≤ val s.s
  su : val s.s ≤ 1
  T : v.t ≤ val s.T
  Tu : val s.T ≤ 1

theorem compatible_of {a b : ℕ} (ha : val a ≤ v.n) (hb : val b ≤ v.b) :
    compatible a b = true :=
  fit ((prod_lower (addL unit.le ha) hb).trans_eq v.bn) unit.ge

theorem n_of {a : ℕ} (h : val a ≤ v.K * v.x) : val (a - scale) ≤ v.n := by
  rw [v.Kx] at h
  apply clip v.np.le
  rw [unit]
  linarith only [h]

theorem baseN (f : Ready c v) (h : Laws v) : val c.baseN ≤ v.N := by
  apply lower_hi
  · have hd := diff_upper unit.ge (addL f.p.le f.r.le)
    have he : v.δ ≤ val (scale - (c.p + c.r)) := by
      unfold LowWindow.Chart.δ
      linarith only [hd]
    exact (ratio_lower (prod_lower f.p.le f.r.le) he v.δp).trans
      ((div_le_iff₀ v.δp).mpr ((h.width.even.le).trans_eq (mul_comm _ _)))
  · have he := addL (diff_lower f.l unit.ge v.oneL.le) f.gap
    exact he.trans (by unfold LowWindow.Chart.N LowWindow.Chart.δ
                       linarith only [v.LK])

theorem HR (h : Laws v) : v.H + v.R < v.K := by
  linarith only [h.high.strong,v.ηe,v.eP,v.IK]

theorem firstN (f : Ready c v) (h : Laws v) : val (WindowCalc.initial c).n ≤ v.n := by
  apply lower_hi
  · apply n_of
    have hc := addL (addL f.p.le f.r.le) (baseN f h)
    have hk : v.P + v.R + v.N = v.K := by rw [LowWindow.Chart.N]; ring
    exact prod_lower (hc.trans_eq hk) f.x.le
  · apply n_of
    have ht := addL f.y.le (prod_lower f.r.le f.x.le)
    rw [← v.Hx,← add_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (HR h).le v.xp.le)

theorem firstB (f : Ready c v) (h : Laws v) : val (WindowCalc.initial c).b ≤ v.b := by
  apply (lower_of_pair f.y.le (diff_upper unit.ge f.x.le)
    (sub_nonneg.mpr v.xu.le)).trans
  exact v.lower_b v.yp.le (sub_nonneg.mpr v.xu.le) h.high.prod.le

theorem stronger (h : Laws v) : v.H + v.P < v.F := by
  have he : v.η - v.R ≤ (v.η - v.R) / v.R :=
    (le_div_iff₀ v.Rp).mpr (mul_le_of_le_one_right (sub_pos.mpr v.Rη).le v.Ru.le)
  linarith only [h.high.strong,h.width.excess,he]

theorem etaFee (h : Laws v) : v.η / v.R < v.F := by
  have he : v.η / v.R = 1 + (v.η - v.R) / v.R := by
    rw [sub_div,div_self v.Rp.ne']
    ring
  rw [he]
  linarith only [v.oneI,h.width.excess]

theorem firstEta (f : Ready c v) (h : Laws v) :
    val (divD (mulD (scale + c.e) c.x - (scale + c.Y)) c.x) ≤ v.η := by
  apply down (v.Rp.trans v.Rη).le
  rw [sub,sum,unit]
  apply max_le (mul_nonneg (v.Rp.trans v.Rη).le (nn _))
  have ht := prod_lower (addL unit.le f.e.le) (le_refl (val c.x))
  have hh := mul_le_mul ((h.width.odd.trans v.Ih).le) f.x.le (nn c.x) v.hp.le
  rw [v.hx] at hh
  linarith only [ht,hh,f.Y]

theorem firstF (f : Ready c v) (h : Laws v) : val (WindowCalc.initial c).F ≤ v.F := by
  have ha := diff_lower f.e.le f.R v.Re.le
  have ht := diff_lower unit.le f.P v.Pu.le
  have h₁ : val ((scale - c.P) / 2) ≤ (1 - v.P) / 2 := by
    refine (cut_down _ _).trans ?_
    norm_num
    linarith only [ht]
  have h₂ : val ((scale - c.P) / 4) ≤ (1 - v.P) / 4 := by
    refine (cut_down _ _).trans ?_
    norm_num
    linarith only [ht]
  refine lower_hi ((addL f.H f.p.le).trans (stronger h).le) (lower_hi
    ((addL (addL unit.le ha) h₁).trans h.width.first.le) (lower_hi ?_
      ((ratio_lower (firstEta f h) f.R v.Rp).trans (etaFee h).le)))
  apply le_trans _ h.width.second.le
  rw [sum,sum,unit,twice]
  linarith only [h₂,ha]

theorem valid (f : Ready c v) (h : Laws v) : Valid (WindowCalc.initial c) v := by
  refine ⟨firstN f h,firstB f h,?_,firstF f h,?_,f.p.le.trans v.Ps.le,v.cP.le.trans f.P,
    v.Uu.le.trans unit.ge,unit.le,?_,?_,v.su.le.trans unit.ge,unit.le,
    v.tu.le.trans unit.ge,unit.le⟩
  · apply le_trans _ v.floor.le
    apply le_trans (cut_down _ _)
    norm_num
  · exact zero.le.trans v.ap.le
  · exact zero.le.trans v.tp.le
  exact zero.le.trans (le_min zero_le_one v.Gp.le)

end SPR.N9.WindowProof
end
