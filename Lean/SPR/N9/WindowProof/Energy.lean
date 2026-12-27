import SPR.N9.WindowProof.Base

/-!
# The high - root mass, inverse denominator and scaled square

A zero lower bound for b can only make the first energy bound vanish.
The other bound uses the independent product y n < 1 - x.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}

theorem mass_le (f : Ready c v) (h : Laws v) (w : Valid s v) : val (mass c s) ≤ v.N := by
  refine lower_hi (baseN f h) (clip v.Np.le ?_)
  have he := ratio_lower (addL unit.le w.n) f.X v.xp
  rw [← v.Kx,mul_div_cancel_right₀ _ v.xp.ne'] at he
  rw [sum,LowWindow.Chart.N]
  linarith only [f.P,f.R,he]

theorem nx_le (f : Ready c v) (h : Laws v) (w : Valid s v)
    {u : WindowCalc.High} (hn : val u.n ≤ v.n) : val (massX c s u) ≤ v.N * v.x := by
  refine lower_hi (prod_lower (mass_le f h w) f.x.le)
    (clip (mul_pos v.Np v.xp).le ?_)
  rw [v.Nx]
  exact sub_le_sub (addL unit.le hn)
    (prod_upper f.X (addU f.P f.R) (add_pos v.Pp v.Rp).le)

theorem inverse (f : Ready c v) (w : Valid s v) : val (mulD c.x s.b) ≤ 1 / v.K :=
  (prod_lower f.x.le w.b).trans_eq v.xb

theorem eta_le (f : Ready c v) (h : Laws v) (w : Valid s v) :
    val (minus (scale + c.e) (mulD c.x s.b)) ≤ v.η := by
  apply minus_le (v.Rp.trans v.Rη).le (addL unit.le f.e.le) (inverse f w)
  rw [mul_one_div]
  exact (div_le_one v.Kp).mpr (h.width.odd.trans v.IK).le

theorem below_energy : v.y * (v.y - v.n) ≤ v.C * v.x^2 := by
  rw [v.Cx]
  apply mul_le_mul_of_nonneg_left _ v.yp.le
  have h := mul_le_mul_of_nonneg_right v.IK.le v.xp.le
  rw [v.Kx] at h
  linarith only [h]

theorem energy_le (f : Ready c v) (h : Laws v) (w : Valid s v) :
    val (energy c s) ≤ v.C * v.x^2 := by
  have hp := (mul_pos v.Cp (sq_pos_of_pos v.xp)).le
  apply lower_hi
  · have ht := minus_le (le_max_left 0 (v.y - v.n)) (addL unit.le f.y.le) w.b
      (show (1 + v.y - max 0 (v.y - v.n)) * v.b ≤ 1 from
        (mul_le_mul_of_nonneg_right
          (by linarith only [le_max_right (0 : ℝ) (v.y - v.n)] :
            1 + v.y - max 0 (v.y - v.n) ≤ 1 + v.n) v.bp.le).trans_eq v.bn)
    apply (prod_lower f.y.le ht).trans
    rw [mul_max_of_nonneg _ _ v.yp.le,mul_zero]
    exact max_le hp below_energy
  apply clip hp
  have hh := diff_upper unit.ge f.x.le
  have hn := prod_lower f.y.le f.y.le
  linarith only [hh,hn,h.high.prod,below_energy (v:=v)]

theorem cost_scale {u : ℝ} (hu : 0 ≤ u) :
    PeakReserve.cost (u * v.x^2) (v.C * v.x^2) = PeakReserve.cost u v.C * v.x^2 := by
  rw [LowWindow.Chart.x,one_div,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv,← div_eq_mul_inv]
  exact PeakReserve.homogeneous v.Lp hu v.Cp.le

theorem complement_le {a b : ℕ} {x y z : ℝ} (hz : 0 ≤ z)
    (ha : x ≤ val a) (hb : val b ≤ y) (h : (1 - z) * y ≤ x) :
    val (complement a b) ≤ z := by
  unfold complement
  split
  · exact zero.le.trans hz
  rename_i e
  have hp := positive.mpr (Nat.pos_of_ne_zero e)
  apply clip hz
  rw [unit]
  have hm : (1 - z) * val b ≤ val a := by
    rcases le_total 0 (1 - z) with hl|hl
    · exact (mul_le_mul_of_nonneg_left hb hl).trans (h.trans ha)
    exact (mul_nonpos_of_nonpos_of_nonneg hl hp.le).trans (nn _)
  linarith only [((le_div_iff₀ hp).mpr hm).trans (div_upper a hp)]

theorem square_gain (f : Ready c v) (h : Laws v) (w : Valid s v) :
    val (complement (costU (mulU (mulU s.s c.P) (mulU c.X c.X)) (energy c s))
      (mulD (scale + c.y) (scale + c.y))) ≤ v.μ := by
  have he := addL unit.le f.y.le
  have hn := prod_upper f.X f.X v.xp.le
  rw [← sq] at hn
  apply complement_le v.μp.le (cost_at (prod_upper (prod_upper w.sMax f.P v.Pp.le)
    hn (sq_nonneg _)) (energy_le f h w)) (prod_lower he he)
  rw [cost_scale (mul_pos v.sp v.Pp).le,← v.hx]
  linarith only [mul_le_mul_of_nonneg_right h.gain.square.le (sq_nonneg v.x)]

theorem two_gain (f : Ready c v) (h : Laws v) (w : Valid s v) :
    val (complement (mulU c.X (mulU s.s c.P))
      (mulD (scale + c.y) (scale + mass c s))) ≤ v.μ := by
  have hn := addL unit.le (mass_le f h w)
  apply complement_le v.μp.le
    (prod_upper f.X (prod_upper w.sMax f.P v.Pp.le) (mul_pos v.sp v.Pp).le)
    (prod_lower (addL unit.le f.y.le) (hn.trans h.width.space.le))
  rw [← v.hx]
  linarith only [mul_le_mul_of_nonneg_right h.gain.two.le v.xp.le]

end SPR.N9.WindowProof
end
