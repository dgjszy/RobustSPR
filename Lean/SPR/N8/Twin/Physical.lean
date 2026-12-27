import SPR.N8.Twin.Fields

/-!
# Restoring both true widths on the six actual nodes

The weak cubic is recovered from its three roots. Only the upper odd
endpoint is evaluated at the middle lower odd root.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {d : Bool} {a b u v x y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right d a b u v x y)

theorem physical : ∃ P : Data (View.spectrum K W.poly d true true)
    (View.spectrum K W.poly d false true), P.toLayout = place R h := by
  obtain ⟨P,hP⟩ := reading R h
  let L := place R h
  let X₀ := ev d (evenAxis W.poly)
  let C₀ := od d (oddAxis W.poly)
  let F := E K d true
  let Z := View.spectrum K W.poly d false true
  have hm := h
  obtain ⟨lo,hi,_,_,_,_,_,_,cb,cu,cv,cx,cy,_,sb,_⟩ := hm
  have hs : startLoss W.chart d = 0 := by simp [startLoss,lo,hi]
  have hx : 0 < X₀.eval 0 := W.positive_at_start d hs
  have hf : 0 < F.eval 0 := E_zero W.stable d true
  have hxn : X₀ ≠ 0 := by intro hz; simp [hz] at hx
  have hfn : F ≠ 0 := by intro hz; simp [hz] at hf
  obtain ⟨px,tx⟩ := (R.four d).top hx L.rp
  obtain ⟨pf,tf⟩ := (W.even_four d true).top hf (L.ap.trans L.aα)
  have ht : (View.spectrum K W.poly d true true).coeff 8 =
      X₀.leadingCoeff * F.leadingCoeff := by rw [W.spectrum_top,tx,tf]
  have h₁ (t : ℝ) : X₀.eval t = X₀.leadingCoeff * even L t :=
    by simpa only [even,L,place,mul_assoc] using (R.four d).factor hxn t
  have h₂ (t : ℝ) : F.eval t = F.leadingCoeff * upper L t :=
    by simpa only [upper,L,place,mul_assoc] using (W.even_four d true).factor hfn t
  have h₃ (i) (hc : cell W.chart W.left W.right d i = 3) :
      Z.eval (W.atNode d i) = 0 := by
    have hz := W.atNode_zero d i
    dsimp only at hz
    rw [hc] at hz
    exact hz
  obtain ⟨qb,_,hb⟩ := W.first_row d b cb
  have hd : C₀.natDegree ≤ 3 := od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _))
  obtain ⟨m,_,he⟩ := Early.cubic_roots hd qb L.bc (L.cx.trans (L.xy.trans L.yd)) (L.dh.trans L.hj)
    (R.root_odd d 1 rfl) (R.root_odd d 3 rfl) (R.root_odd d 5 rfl)
  refine ⟨⟨P,ev d (evenWidth K),D K d,X₀.leadingCoeff,F.leadingCoeff,m,px,pf,ht,
    Nat.le_of_add_right_le (W.spectrum_degree _ _ _),W.ray _ _ _ hs,?_,?_,?_,?_,?_,
    fun _ h => W.spectrum_nonneg _ _ _ _ h,?_,W.even_width _,W.odd_width _,
    ?_,?_,?_,?_⟩,hP⟩
  · intro t
    rw [hP,← h₁ t,W.even_difference]
  · rw [hP]; exact h₃ _ cx
  · rw [hP]; exact h₃ _ cy
  · rw [hP]; exact W.upper_zero_at d u (Or.inl cu)
  · rw [hP]; exact W.upper_zero_at d v (Or.inl cv)
  · rw [hP,← h₂,← even_gap,eval_sub]
    exact sub_lt_self _ (W.even_middle d false (W.band_lt d (by decide))
      (W.band_lt d (by decide)))
  · rw [hP,ht]
    have hz := R.root_odd d 1 rfl
    change C₀.eval L.c = 0 at hz
    change (X₀*F+X*C₀*H K d true).eval L.c = _
    rw [eval_add,eval_mul,eval_mul,eval_mul,hz,mul_zero,zero_mul,add_zero,h₁,h₂]
    ring
  · rw [hP]
    exact hb.trans (by rw [he]; rfl)
  · intro t ht
    rw [hP,spectrum_gap,he]
    simp only [third,L,add_sub_cancel_right]
    exact W.spectrum_nonneg _ _ _ _ ht
  · rw [hP]
    have hneg : (H K d false).eval L.b < 0 := by
      have hz := W.actual_odd d b
      rw [cb,sb] at hz
      exact hz
    have hw := (W.odd_width d).mono L.bp.le (L.bc.trans (L.ck.trans L.kz)).le
    have hz : (H K d false).eval L.z = 0 := W.band_odd_zero d 3 false (by decide)
    rw [← eval_gap,← eval_gap,hz] at hw
    have hi : (H K d true).eval L.b < (H K d true).eval L.z := by linarith only [hw,hneg]
    rw [W.odd_factor,W.odd_factor] at hi
    exact lt_of_mul_lt_mul_left hi (neg_pos.mpr (H_top K d W.stable true)).le

end
end SPR.N8.Twin
