import SPR.N9.ShortGap.Points

/-!
# Increasing rational mass and the two dependent endpoints
-/

namespace SPR.N9.ShortGap

noncomputable section


open SPR.N8 SPR.N8.Stack SPR.N8.Certificate.Grid
open SPR.N8.Stack.Test (vl vh rl rh ql qh bl bh mh)
open SPR.N8.Horizontal.Test (l1 l2 l3 l4 h1 h2 h3 h4 val Exact exact_val below above)

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

omit h in
theorem normalized {a c d e : Fr} {x y z w : ℝ} (ha : Hi a x) (hc : Hi c y)
    (hd : Lo d z) (he : Lo e w) (hx : 0 < x) :
    Hi (a * c / (1 + d * a * e)) (x * y / (1 + z * x * w)) := by
  have hp := hd.nn
  have hq := he.nn
  have ht := hc.div ((l1.div ha hx).add (hd.mul he)) (by positivity)
  rw [show x * y / (1 + z * x * w) = y / (1 / x + z * w) by field_simp]
  refine ⟨ht.nn,?_⟩
  apply le_trans (le_of_eq _) ((mul_le_mul_of_nonneg_right ht.le
    (Nat.cast_nonneg (α := ℝ) a.d)).trans (le_of_eq _))
  · change _*(↑(a.d * c.d * (1 * (d.d * a.d * e.d) + d.n * a.n * e.n * 1)):ℝ) =
      _*(↑(c.d * (1 * a.d * (d.d * e.d) + d.n * e.n * (1 * a.n))):ℝ) * a.d
    push_cast
    ring
  change (↑(c.n * (1 * a.n * (d.d * e.d))):ℝ) * a.d = (↑(a.n * c.n * (1 * (d.d * a.d * e.d))):ℝ)
  push_cast
  ring

theorem highL : Hi (lh b) (rate F) := by
  have h₁ := (l1.sub h.sh F.st.le).mul (l1.sub h.highM (mt F).le)
  have h₂ := h1.sub h₁ (mul_le_one₀ (sub_le_self _ F.sp.le)
    (sub_pos.mpr (mt F)).le (sub_le_self _ (mpos F).le))
  have t₁ : Lo 13 13 := by simpa using Lo.nat 13
  have t₂ : Hi 10 10 := by simpa using Hi.nat 10
  have ht := normalized h.highR h₂ h.sl
    (l1.add ((t₁.div t₂ (by norm_num)).div h.ah F.ap)) F.rp
  exact roundUp ((h.highM.add ht).weaken (positive F).le h.hf.top)

theorem highZ : Hi (zh b) F.z := by
  have hn := positive F
  have hh := ((l1.div h.sh F.sp).sub h1 (sub_pos.mp F.hp).le)
  conv_rhs => rw [z_eq F]
  exact roundUp (h1.div ((l1.div h.highL hn).add hh)
    (add_pos (one_div_pos.mpr hn) F.hp))

theorem highY : Hi (yh b) F.y := by
  have hn := positive F
  have hh := ((h1.div h.sl F.sp).sub l1 (sub_pos.mp F.hp).le)
  have hz := one_pos.trans (lt_add_of_pos_right (1:ℝ) (mul_pos hn F.hp))
  conv_rhs => rw [y_eq F]
  exact roundUp (h1.sub (l1.div (h1.add (h.highL.mul hh)) hz)
    (div_le_self zero_le_one (le_add_of_nonneg_right (mul_pos hn F.hp).le)))

theorem lowP : Lo (pl b) F.p :=
  h.kl.div (h1.add ((h1.sub h.kl F.kt.le).mul h.highZ))
    (add_pos one_pos (mul_pos (sub_pos.mpr F.kt) F.zp))

theorem highG : Hi (gh b) F.g :=
  ((h1.sub h.lowP F.pt.le).pow 2).sub
    ((h.lowP.pow 2).mul (l1.sub h.highY F.yt.le)) (sub_nonneg.mp h.hf.gp.le)

theorem gpos : (gh b).valid 0 = false :=
  h.highG.reject (by simpa using Lo.nat 0) h.hf.gp

theorem highE : Hi (eh b) F.E := roundUp (h.highL.mul h.highG)

theorem highA : Hi (ShortGap.ah b) F.A :=
  (h.highE.weaken F.Ap.le h.hf.late.le).best ((h2.mul h.highB).weaken F.Ap.le h.hf.early)

end Inside
end
end SPR.N9.ShortGap

