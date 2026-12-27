import SPR.N8.Horizontal.Data

/-!
# Reading the genuine corners without separately rescaling any denominator
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {o : Bool} {a b u v w y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v w y)

theorem physical : ∃ P : Data (View.spectrum K W.poly o true true)
    (View.spectrum K W.poly o true false), P.toLayout = place R h ∧
      P.E = ev o (evenWidth K) ∧ P.f = (E K o true).leadingCoeff := by
  let A := place R h
  let S := View.spectrum K W.poly o true true
  let Q := View.spectrum K W.poly o true false
  let T := od o (oddAxis W.poly)
  let X₀ := ev o (evenAxis W.poly)
  let F := E K o true
  have ht := h
  obtain ⟨lo,hi,hab,_,huv,_,_,ca,cb,cu,cv,cw,cy,_,sb,su,sv,_⟩ := ht
  have hs : startLoss W.chart o = 0 := by simp [startLoss,lo,hi]
  have h₁ : 0 < X₀.eval 0 := W.positive_at_start _ hs
  have h₂ : 0 < F.eval 0 := E_zero W.stable o true
  have h₃ : X₀ ≠ 0 := by intro hz; simp [hz] at h₁
  have h₄ : F ≠ 0 := by intro hz; simp [hz] at h₂
  obtain ⟨px,tx⟩ := (R.four o).top h₁ A.rp
  obtain ⟨pf,tf⟩ := (W.even_four o true).top h₂ (A.ap.trans A.aα)
  have top : S.coeff 8 = X₀.leadingCoeff*F.leadingCoeff := by rw [W.spectrum_top,tx,tf]
  have also : Q.coeff 8 = S.coeff 8 := by rw [W.spectrum_top,W.spectrum_top]
  have zero (i) (hc : cell W.chart W.left W.right o i = 1 ∨
      cell W.chart W.left W.right o i = 5) : Q.eval (W.atNode o i) = 0 := by
    have hz := W.atNode_zero o i
    dsimp only at hz
    rcases hc with hc|hc <;> rw [hc] at hz <;> exact hz
  have hd : Q.natDegree ≤ 8 := Nat.le_of_add_right_le (W.spectrum_degree _ _ _)
  obtain ⟨hq,hq'⟩ := squares (W.ray _ _ _ hs) hd A.ap A.ab A.bw A.wy
    (zero _ (Or.inl ca)) (zero _ (Or.inl cb)) (zero _ (Or.inr cw)) (zero _ (Or.inr cy))
  have hx (t : ℝ) : X₀.eval t = X₀.leadingCoeff*even A t :=
    by simpa only [even,A,place,mul_assoc] using (R.four o).factor h₃ t
  have hf (t : ℝ) : F.eval t = F.leadingCoeff*upper A t :=
    by simpa only [upper,A,place,mul_assoc] using (W.even_four o true).factor h₄ t
  obtain ⟨qa,_,ha⟩ := W.first_row o a ca
  obtain ⟨qb,_,hb⟩ := W.first_row o b cb
  have hT : T.natDegree ≤ 3 := od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _))
  obtain ⟨m,hm,he⟩ := Early.cubic_roots hT qb A.bc A.cd (A.dy.trans A.yj)
    (R.root_odd o 1 rfl) (R.root_odd o 3 rfl) (R.root_odd o 5 rfl)
  have hg (t) : S.eval t = Q.eval t+t*(m*third A t)*(D K o).eval t :=
    by rw [spectrum_gap,he]; rfl
  have hw := W.odd_width o
  have h₅ := debit (c := A.c) (d := A.d) (j := A.j) (D_degree K o) hm (hw.coeff 3) hg
  rw [hq',also] at h₅
  have pos : 0 < S.coeff 8 := top.trans_gt (mul_pos px pf)
  obtain ⟨L,M,⟨hl,hn⟩,hg'⟩ := A.separation (gate R h) pos h₅
    (W.no_paid o hab huv ca cb cu cv sb su sv)
    (ha.trans_gt (mul_pos (mul_pos A.ap qa) (hw.pos _ A.ap)))
    (hb.trans_gt (mul_pos (mul_pos A.bp qb) (hw.pos _ A.bp)))
    (W.ray _ _ _ hs) (Nat.le_of_add_right_le (W.spectrum_degree _ _ _))
    (W.upper_zero_at o u (Or.inl cu)) (W.upper_zero_at o v (Or.inl cv))
  have eq (t : ℝ) (hz : T.eval t = 0) :
      Q.eval t = S.coeff 8*even A t*upper A t := by
    change (X₀*F+X*T*H K o false).eval t = _
    rw [eval_add,eval_mul,eval_mul,eval_mul,hz,mul_zero,zero_mul,add_zero,hx,hf,top]
    ring
  have low (z : Bool) (t) (hp : 0 < t) :
      X₀.leadingCoeff*even A t*(ev o (evenWidth K)).eval t ≤
        (View.spectrum K W.poly o true z).eval t := by
    rw [← hx,← W.even_difference]
    exact le_add_of_nonneg_left (W.spectrum_nonneg _ _ _ _ hp)
  exact ⟨⟨A,L,M,ev o (evenWidth K),D K o,m,F.leadingCoeff,X₀.leadingCoeff,px,pf,hm,
    top,also,hl,hn,gate R h,W.even_width _,hw,D_degree _ _,hq,hg',hg,
    fun _ hp => W.spectrum_nonneg _ _ _ _ hp,eq _ (R.root_odd o 1 rfl),eq _ (R.root_odd o 3 rfl),
    low false,low true⟩,rfl,rfl,rfl⟩

end
end SPR.N8.Horizontal
