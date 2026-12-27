import SPR.N9.ShortGap.Lower

/-!
# Bounding the early root and the remaining mass using one lower rate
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
private theorem ratio {a b : Fr} {x y z : ℝ} (ha : Hi a x) (hb : Lo b y)
    (hz : 0 ≤ z) (he : y * z ≤ x) : Hi (a / b) z := by
  rcases hb.nn.eq_or_lt with ht|ht
  · have hn : b.n = 0 := by
      have := hb.le
      simpa [← ht] using this
    refine ⟨hz,?_⟩
    change z * (↑(a.d * b.n):ℝ) ≤ _
    simp [hn]
  · exact (ha.div hb ht).weaken hz ((le_div_iff₀ ht).mpr (by rwa [mul_comm]))


variable {i : ℕ} (hc : charge b i = true)

include hc

theorem highI : Hi (inner b (lower b i)) F.I := by
  obtain ⟨l,hl,ha,hl₁,hl₂⟩ := h.low hc
  have hd := roundUp ((h.highE.sub hl₁ (ha.trans h.hf.late.le)).div
    (l1.add (((l1.div h.sh F.sp).sub h1 (sub_pos.mp F.hp).le).mul hl₁))
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg F.hp.le hl)))
  change Hi (gap b (lower b i)) (F.D l) at hd
  have hx := (h.highQ.mul (h1.sub h.al F.at'.le)).add (h.highR.mul hd)
  have hr := ratio hx (h.al.clip hd) F.Ip.le (by
    rcases le_total 0 (F.a - F.D l) with ht|ht
    · rw [max_eq_right ht]
      have hm := h.hf.inner l hl ha
      rw [Scale.q] at hm ⊢
      linarith only [hm]
    rw [max_eq_left ht,zero_mul]
    exact hx.nn)
  have hu := add_pos one_pos F.zp
  have hj := (h4.mul h.sh).mul ((h.highV.div
    (l1.add ((l1.sub h.highY F.yt.le).div (h1.add h.highZ) hu))
    (add_pos one_pos (div_pos (sub_pos.mpr F.yt) hu))).pow 2)
  exact roundUp ((hr.best (hj.weaken F.Ip.le h.hf.deposit)).best (h1.weaken F.Ip.le F.It.le))

theorem highW : Hi (radius b (lower b i)) F.W := by
  obtain ⟨l,hl,ha,hl₁,_⟩ := h.low hc
  have ht := pow_lt_one₀ F.kp.le F.kt (by decide : 2 ≠ 0)
  have hk := h1.clip (((h.kl.pow 2).div (h1.sub (h.kl.pow 2) ht.le)
    (sub_pos.mpr ht)).div (h1.add h.highZ) (add_pos one_pos F.zp))
  have hr := (hl₁.div h.highL (positive F)).div (h1.add h.highZ) (add_pos one_pos F.zp)
  have hp := h.highV.mul (h1.add ((h.sh.div h.lowM (mpos F)).mul hk))
  have hu := hp.div (l1.add hr) (add_pos_of_pos_of_nonneg one_pos hr.nn)
  exact roundUp (hu.weaken (F.rp.trans h.hf.high).le (h.hf.payment l hl ha))

end Inside
end
end SPR.N9.ShortGap

