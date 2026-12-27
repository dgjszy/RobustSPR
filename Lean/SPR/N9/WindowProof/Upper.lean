import SPR.N9.WindowProof.High

/-!
# Two upper bounds for the same early share

Both derivations clear denominators before rounding. The linear
coefficient of R in the second bound may have either sign.
-/

noncomputable section
namespace SPR.N9.WindowProof
open WindowCalc Dyadic
open LowWindow (Laws)
local notation "Data9" => LowWindow.Chart

variable {c : Tile} {v : Data9} {s : State}
variable {u : WindowCalc.High}

theorem short (f : Ready c v) (w : Valid s v) (h : Laws v) (hu : Higher u v) :
    let m := lo scale u.B
    v.U ≤ val (cap (s.s - mulD m c.r) (u.B + mulD m (c.p - c.r))) := by
  let m := lo scale u.B
  have hm : val m ≤ v.m := clamp hu.B
  apply guarded v.Uu.le
  have hc : val c.r + v.U * val (c.p - c.r) ≤ v.c := by
    rw [v.ident,sub,max_eq_right (sub_nonneg.mpr f.rp)]
    linarith only [mul_le_mul_of_nonneg_left f.r.le (sub_pos.mpr v.Uu).le,
      mul_le_mul_of_nonneg_left f.p.le v.Up.le]
  have he := mul_le_mul hm hc
    (add_nonneg (nn c.r) (mul_nonneg v.Up.le (nn _))) v.mp.le
  have ha := mul_le_mul_of_nonneg_left hu.B v.Up.le
  have hb := mul_le_mul_of_nonneg_left (mul_lower m (c.p - c.r)) v.Up.le
  change v.U * val (u.B + mulD m (c.p - c.r)) ≤ val (s.s - mulD m c.r)
  rw [sum]
  apply le_trans _ (diff_upper (le_refl _) (le_refl _))
  linarith only [h.early.short,w.sMax,ha,hb,he,mul_lower m c.r]

theorem sign (f : Ready c v) (hu : Higher u v) :
    val (scale + c.p + mulD c.r (u.B - scale) - mulU c.R (scale - u.B)) ≤
      1 + v.P + (v.B - 1) * v.R := by
  have hs : 1 + (val u.B - 1) * v.R > 0 := by
    linarith only [v.Ru,mul_nonneg (nn u.B) v.Rp.le]
  have hm := mul_le_mul_of_nonneg_right hu.B v.Rp.le
  apply clip (by linarith only [hs,hm,v.Pp])
  rw [sum,sum,unit]
  have hl := prod_lower f.r.le (le_refl (val (u.B - scale)))
  have hr := prod_upper f.R (le_refl (val (scale - u.B))) (nn _)
  have ht : val (u.B - scale) - val (scale - u.B) = val u.B - 1 := by
    rw [sub,sub,unit]
    grind
  linarith only [hl,hr,hm,f.p,congrArg (fun z => z * v.R) ht]

theorem upperU_le (f : Ready c v) (w : Valid s v) (h : Laws v) (hu : Higher u v) :
    v.U ≤ val (upperU c s u) := by
  refine upper_lo w.w (upper_lo (short f w h hu) (guarded v.Uu.le ?_))
  have he := prod_lower hu.B (sign f hu)
  linarith only [mul_le_mul_of_nonneg_left he v.Up.le,h.early.line,w.sMax]

theorem upperU_one (c : Tile) (w : Valid s v) (u : WindowCalc.High) :
    val (upperU c s u) ≤ 1 := by
  dsimp only [upperU]
  rw [small]
  exact (min_le_left _ _).trans w.wu

theorem upperC_le (f : Ready c v) (w : Valid s v)
    {a : ℕ} (ha : v.U ≤ val a) : v.c ≤ val (upperC c s a) := by
  refine upper_lo (upper_lo (v.cP.le.trans f.P) (v.cs.le.trans w.sMax)) ?_
  rw [v.ident,sum]
  apply le_trans _ (add_le_add le_rfl (mul_upper _ _))
  have he := mul_le_mul_of_nonneg_left ha (nn (c.P - c.R))
  rw [sub,max_eq_right (sub_nonneg.mpr f.RP)] at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_right f.P v.Up.le,
    mul_le_mul_of_nonneg_right f.R (sub_pos.mpr v.Uu).le]

end SPR.N9.WindowProof
end
