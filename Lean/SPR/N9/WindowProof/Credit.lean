import SPR.N9.WindowProof.Fourth

/-!
# Updating the inverse gain from the low ratio

Only a lower credit bounded by one enters the fractional function.
This makes it increasing in P. For the affine rule the same credit
is at most 1 - R, so lowering the interpolation weight is safe.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}
variable {u : WindowCalc.High}
variable {l : WindowCalc.Low}

theorem read_le (f : Ready c v) {a : ℕ} (ha : val a ≤ 1) :
    val (divD (mulD (scale - c.R) (mulD (scale + c.p) a)) (scale + mulU c.p a)) ≤
      v.read (val a) := by
  have hp := prod_lower (diff_lower unit.le f.R v.Ru.le)
    (prod_lower (addL unit.le (le_refl (val c.p))) (le_refl (val a)))
  have hv := addU unit.ge (mul_upper c.p a)
  have hx := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (nn c.p) (nn a))
  have hy := add_pos_of_pos_of_nonneg one_pos (mul_nonneg v.Pp.le (nn a))
  apply (ratio_lower hp hv hx).trans
  rw [LowWindow.Chart.read,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr v.Ru).le
  rw [div_le_div_iff₀ hx hy]
  linarith only [mul_nonneg (mul_nonneg (sub_pos.mpr f.p).le (nn a)) (sub_nonneg.mpr ha)]

theorem read_one {a : ℕ} (ha : val a ≤ 1) : v.read (val a) ≤ 1 := by
  have he := add_pos_of_pos_of_nonneg one_pos (mul_nonneg v.Pp.le (nn a))
  rw [LowWindow.Chart.read]
  apply mul_le_one₀ (sub_le_self _ v.Rp.le)
  · exact div_nonneg (mul_nonneg (add_pos one_pos v.Pp).le (nn a)) he.le
  exact (div_le_one he).mpr (by linarith only [ha])

theorem credit (f : Ready c v) (h : Laws v) {a : ℕ}
    (hg : val a ≤ (1 - v.e) * v.G) (ha : val a ≤ 1) :
    let b := divD (mulD (scale - c.R) (mulD (scale + c.p) a)) (scale + mulU c.p a)
    val (scale - mulU (divU c.P c.h) (scale - b)) ≤ v.μ := by
  have ht := ratio_upper f.P f.h (zero_lt_one.trans_le f.oneH)
  have hs := diff_upper unit.ge (read_le f ha)
  have hm := prod_upper ht hs (sub_nonneg.mpr (read_one (v:=v) ha))
  rw [div_mul_eq_mul_div] at hm
  have he := (lt_div_iff₀ v.hp).mpr (h.gain.credit (val a) (nn a) hg)
  apply clip v.μp.le
  rw [unit]
  linarith only [hm,he]

theorem tilt (f : Ready c v) (h : Laws v) {a : ℕ}
    (hg : val a ≤ (1 - v.e) * v.G) (ha : val a ≤ 1 - v.R) :
    val (a + mulD (divD (scale - c.P) (scale - c.r)) (scale - (c.R + a))) ≤ v.μ := by
  have hz := sub_pos.mpr v.cu
  have hp : val (divD (scale - c.P) (scale - c.r)) ≤ v.Z :=
    ratio_lower (diff_lower unit.le f.P v.Pu.le)
      (diff_upper unit.ge (f.r.trans v.Rc).le) hz
  have hv : val (scale - (c.R + a)) ≤ 1 - v.R - val a := by
    rw [sub,sum,unit]
    exact max_le (by linarith only [ha]) (by linarith only [f.R])
  have hu : v.Z ≤ 1 := (div_le_one hz).mpr (sub_le_sub_left v.cP.le _)
  have hd : 0 ≤ v.Z := (nn _).trans hp
  rw [sum]
  linarith only [prod_lower hp hv,h.gain.tilt,
    mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right v.rR.le hd]

theorem nextM_le (f : Ready c v) (h : Laws v) (hu : Higher u v) {g : ℕ}
    (hg : val g ≤ min 1 v.G) : val (nextM c u g) ≤ v.μ := by
  have ht := diff_lower unit.le f.E v.eu.le
  have hv := prod_lower ht (le_min_iff.mp hg).2
  have ha := prod_lower ht (le_min_iff.mp hg).1
  rw [mul_one] at ha
  exact lower_hi hu.m (lower_hi (credit f h hv (ha.trans (sub_le_self _ v.ep.le)))
    (tilt f h hv (ha.trans (sub_le_sub_left v.Re.le _))))

/-- The full transition preserves all bounds on the very same v. -/
theorem advance_valid (f : Ready c v) (w : Valid s v) (h : Laws v)
    (hu : Higher u v) (hl : Lower l v) : Valid (advance c s u l) v := by
  have hb := nextB_le f w h hu hl
  have hg := nextG_le f w h hu hl hb
  have hm := nextM_le f h hu hg
  have ht := t_top f w h hu hl hg
  refine ⟨hu.n,hb,hm,hu.F,hu.a,hl.sm,hl.cMax,hl.w,hl.wu,hl.t,hg,
    s_top f w ht,?_,ht,t_unit c w u l _⟩
  dsimp only [advance]
  rw [small]
  exact (min_le_left _ _).trans w.su

end SPR.N9.WindowProof
end
