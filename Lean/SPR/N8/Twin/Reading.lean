import SPR.N8.Twin.Place

/-!
# All three pairs on the upper corner

The factorization, upper distance test and first product inequality all
refer to this same spectrum. The first two rows supply the tangent exclusion.
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {d : Bool} {a b u v x y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right d a b u v x y)

/-- Physical factorization and the three retained distances on the last chord. -/
structure Initial (S : ℝ[X]) extends Layout where
  A : Pair
  B : Pair
  small : A.p < a^2
  top : 0 < S.coeff 8
  fact : ∀ t, S.eval t = S.coeff 8*A.val t*B.val t*(v-t)^2*(u-t)^2
  low : Lower S a b u v r g j
  high : Upper S x y u v g j n
  sa : 0 < S.eval a
  sb : 0 < S.eval b
  sx' : 0 < S.eval x
  distance : (u-c)*(v-c) < (c-a)*(c-b)

theorem reading :
    let L := place R h
    let S := View.spectrum K W.poly d true true
    ∃ P : Initial S, P.toLayout = L := by
  let L := place R h
  have z := head R h
  dsimp only at z
  obtain ⟨lo,hi,hab,_,huv,_,_,ca,cb,cu,cv,cx,cy,sa,sb,su,sv,sx,sy⟩ := h
  let f := W.atNode d
  let S := View.spectrum K W.poly d true true
  let P := ev d (evenAxis W.poly)
  let Q := od d (oddAxis W.poly)
  have hd : Q.natDegree ≤ 3 := od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _))
  have hstart : startLoss W.chart d = 0 := by simp [startLoss,lo,hi]
  have hs : S.natDegree ≤ 8 := (Nat.le_add_right _ _).trans (W.spectrum_degree d true true)
  have hR := W.ray d true true hstart
  obtain ⟨J,hJ⟩ := Head.extract hR hs (W.atNode_pos d u) (W.atNode_mono d huv)
    (W.upper_zero_at d u (Or.inl cu)) (W.upper_zero_at d v (Or.inl cv))
  obtain ⟨qa,ea,ha⟩ := W.first_row d a ca
  obtain ⟨qb,eb,hb⟩ := W.first_row d b cb
  have ga : 0 < (H K d false).eval (f a) := by
    have hh := W.actual_odd d a
    rw [ca,sa] at hh
    exact hh
  have gb : (H K d false).eval (f b) < 0 := by
    have hh := W.actual_odd d b
    rw [cb,sb] at hh
    exact hh
  have c₁ := R.root_odd d 1 rfl
  have c₂ := R.root_odd d 3 rfl
  have c₃ := R.root_odd d 5 rfl
  obtain ⟨he,_,hu⟩ := Head.early_full z (R.four d) hd c₁ c₂ c₃ ea eb ha hb qa qb ga gb
    (W.odd_width d) hJ
  obtain ⟨hp,hqx,ex⟩ := W.third_cell d x cx
  obtain ⟨_,hqy,ey⟩ := W.third_cell d y cy
  have hf := W.even_middle d true (z.fv.trans z.vx) (z.xy.trans (z.ym.trans z.mg))
  have gx : (H K d true).eval (f x) < 0 := by
    have hh := W.actual_odd d x
    rw [cx,sx] at hh
    exact hh
  have gy : 0 < (H K d true).eval (f y) := by
    have hh := W.actual_odd d y
    rw [cy,sy] at hh
    exact hh
  have ee (w : ℝ) : S.eval w =
      P.eval w * (E K d true).eval w + w * Q.eval w * (H K d true).eval w := by
    simp only [S,View.spectrum,P,Q,eval_add,eval_mul,eval_X]
  obtain ⟨hx,hl⟩ := Chord.three_factors z.order hd c₁ c₂ c₃ (W.atNode_pos d x) ex ey ee
    (hR.nonneg _ (W.atNode_pos d y).le) hp hf hqx hqy gx gy
  have ha' := ha.trans_gt (mul_pos (mul_pos L.ap qa) ((W.odd_width d).pos _ L.ap))
  have hb' := hb.trans_gt (mul_pos (mul_pos L.bp qb) ((W.odd_width d).pos _ L.bp))
  have ht : 0 < S.coeff 8 := by
    obtain ⟨p₁,h₁⟩ := (R.four d).top (W.positive_at_start _ hstart) L.rp
    obtain ⟨p₂,h₂⟩ := (W.even_four d true).top (E_zero W.stable d true) (L.ap.trans L.aα)
    rw [W.spectrum_top,h₁,h₂]
    exact mul_pos p₁ p₂
  have hh := first_grows hJ L.rp L.ra L.ab L.bu L.uv (L.vk.trans L.kg) L.gj ha' he
  have tt := last_falls hJ L.up L.uv L.vx L.xy L.yg L.gj L.gn hx hl
  obtain ⟨A,B,hp',hf'⟩ := Twin.choose L.ap L.ab L.bx L.xy ht
    (W.no_paid d hab huv ca cb cu cv sb su sv) ha' hb' hJ.ray hJ.degree hJ.top hJ.factor hh tt
  exact ⟨⟨L,A,B,hp',ht,hf',he,hl,ha',hb',hx,hu⟩,rfl⟩

end
end SPR.N8.Twin
