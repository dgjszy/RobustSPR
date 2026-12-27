import SPR.N9.WindowProof.Upper

/-!
# From the true share to the weak share

At the low end we control r relative to c. At the high end the fraction
(1 - sx) / (1 - cx) decreases in x, so both occurrences use the lower endpoint.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}
variable {u : WindowCalc.High}

def W₁ (v : Data9) := v.W * (v.V / (1 - v.c * v.x))

theorem W₁p (v : Data9) : 0 < W₁ v :=
  mul_pos v.Wp (div_pos v.Vp (sub_pos.mpr v.cx))

theorem W₁_le (v : Data9) : W₁ v ≤ v.W :=
  mul_le_of_le_one_right v.Wp.le ((div_le_one (sub_pos.mpr v.cx)).mpr
    (sub_le_sub_left (mul_le_mul_of_nonneg_right v.cs.le v.xp.le) _))

theorem W_eq (v : Data9) : v.c = v.W + (1 - v.W) * v.r := by
  rw [LowWindow.Chart.W]
  have hr := sub_pos.mpr v.ru
  field_simp
  ring

theorem ratio (h : Laws v) :
    v.c * (v.m * v.R / v.s) ≤ v.r ∧ v.m * v.R / v.s ≤ 1 := by
  rw [← mul_div_assoc,div_le_iff₀ v.sp,div_le_one v.sp]
  exact ⟨by linarith only [h.early.first], (mul_le_of_le_one_left v.Rp.le
    (min_le_left _ _)).trans (v.RP.trans v.Ps).le⟩

theorem weak_le (f : Ready c v) (w : Valid s v) (h : Laws v) (hu : Higher u v)
    {j : ℕ} (hj : v.c ≤ val j) (hj' : val j ≤ 1) :
    v.W ≤ val (weakShare c s u j) := by
  let d := divD (mulD j (mulD (lo scale u.B) c.r)) s.s
  have hd : val d ≤ val j * (v.m * v.R / v.s) := by
    rw [← mul_div_assoc]
    exact ratio_lower (prod_lower le_rfl (prod_lower (clamp hu.B) f.r.le)) w.sMax v.sp
  have hr := ratio h
  have he : val d ≤ 1 := (hd.trans (mul_le_of_le_one_right (nn _) hr.2)).trans hj'
  have hv := mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.mpr hj)
  have hm : val d ≤ v.r + (val j - v.c) := by linarith only [hr.1,hv,hd]
  apply guarded v.Wu.le
  change v.W * val (scale - d) ≤ val (j - d)
  rw [sub,unit,max_eq_right (sub_nonneg.mpr he)]
  apply le_trans _ (diff_upper (le_refl _) (le_refl _))
  linarith only [W_eq v,mul_le_mul_of_nonneg_left hm (sub_pos.mpr v.Wu).le,
    mul_nonneg (sub_nonneg.mpr hj) v.Wp.le]

theorem monotone_discount (f : Ready c v) :
    W₁ v * (1 - v.c * val c.x) ≤ v.W * (1 - v.s * val c.x) := by
  rw [W₁,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ v.Wp.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr v.cx),LowWindow.Chart.V]
  linarith only [mul_pos (sub_pos.mpr v.cs) (sub_pos.mpr f.x)]

theorem discounted_le (f : Ready c v) (w : Valid s v)
    {j W : ℕ} (hj : v.c ≤ val j) (hw : v.W ≤ val W) :
    W₁ v ≤ val (discounted c s W j) := by
  have hu := W₁_le v
  refine upper_lo (hu.trans hw) (guarded (hu.trans v.Wu.le) ?_)
  have hx := mul_le_mul_of_nonneg_left f.x.le v.cp.le
  have hd := diff_lower unit.le (prod_upper hj (le_refl (val c.x)) (nn _))
    (hx.trans v.cx.le)
  have ht := diff_upper unit.ge (prod_lower w.sm (le_refl (val c.x)))
  have hs := (mul_le_mul_of_nonneg_left f.x.le v.sp.le).trans v.sx.le
  exact (mul_le_mul_of_nonneg_left hd (W₁p v).le).trans
    ((monotone_discount f).trans (prod_upper hw ht (sub_nonneg.mpr hs)))

end SPR.N9.WindowProof
end
