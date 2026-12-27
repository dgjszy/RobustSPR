import SPR.N8.Vertical.Odd
import SPR.N8.Vertical.Split

/-!
# Simultaneous recovery of the spectra on the same physical chart
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {a b u v w y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right a b u v w y)

theorem physical :
    ∃ P : Sheets (View.spectrum K W.poly true true true)
      (View.spectrum K W.poly true false true), P.toLayout = place R h ∧
        P.E = ev true (evenWidth K) ∧ P.D = D K true ∧
        P.q = -(H K true true).coeff 3 := by
  let A := place R h
  let S := View.spectrum K W.poly true true true
  let Q := View.spectrum K W.poly true false true
  let X₀ := ev true (evenAxis W.poly)
  let F := E K true true
  have hs : startLoss W.chart true = 0 := by simp [startLoss,h.2.1]
  have h₁ : 0 < X₀.eval 0 := W.positive_at_start _ hs
  have h₂ : 0 < F.eval 0 := E_zero W.stable true true
  have h₃ : X₀ ≠ 0 := by intro hz; simp [hz] at h₁
  obtain ⟨px,tx⟩ := (R.four true).top h₁ A.rp
  obtain ⟨pf,tf⟩ := (W.even_four true true).top h₂ (W.band_pos true 0 true)
  obtain ⟨pg,tg⟩ := (W.even_four true false).top
    (E_zero W.stable true false) (W.band_pos true 0 false)
  have top : S.coeff 8 = X₀.leadingCoeff*F.leadingCoeff := by rw [W.spectrum_top,tx,tf]
  have pos : 0 < Q.coeff 8 := by rw [W.spectrum_top,tx,tg]; exact mul_pos px pg
  have ht := h
  obtain ⟨_,_,_,_,_,_,_,ca,cb,cu,cv,cw,cy,_⟩ := ht
  have hd : S.natDegree ≤ 8 := Nat.le_of_add_right_le (W.spectrum_degree _ _ _)
  obtain ⟨he,_⟩ := Horizontal.squares (W.ray _ _ _ hs) hd A.ap A.ab A.bw A.wy
    (W.upper_zero_at _ _ (.inl ca)) (W.upper_zero_at _ _ (.inl cb))
    (W.upper_zero_at _ _ (.inr cw)) (W.upper_zero_at _ _ (.inr cy))
  have hz (i) (ci : cell W.chart W.left W.right true i = 3) :
      Q.eval (W.atNode true i) = 0 := by
    have hy := W.atNode_zero true i
    dsimp only at hy
    rw [ci] at hy
    exact hy
  obtain ⟨L,M,hl,hf⟩ := split (W.ray _ _ _ hs) (Nat.le_of_add_right_le
    (W.spectrum_degree _ _ _)) pos A.up A.uv (hz _ cu) (hz _ cv)
  have hx (t : ℝ) : X₀.eval t = X₀.leadingCoeff*four A t :=
    by simpa only [four,A,place,mul_assoc] using (R.four true).factor h₃ t
  obtain ⟨m,hm,hT⟩ := odd R h
  have hh (t) : S.eval t = Q.eval t+X₀.leadingCoeff*four A t*(ev true (evenWidth K)).eval t :=
    by rw [← hx]; exact (W.even_difference true true t).symm
  have eq (t : ℝ) (ht : X₀.eval t = 0) :
      S.eval t = t*(m*third A t)*(-(H K true true).coeff 3*upper A t) := by
    change (X₀*F+X*od true (oddAxis W.poly)*H K true true).eval t = _
    rw [eval_add,eval_mul,eval_mul,eval_mul,eval_X,ht,zero_mul,zero_add,hT,W.odd_factor]
    rfl
  have low (z : Bool) (t) (hp : 0 < t) :
      t*(m*third A t)*(D K true).eval t ≤ (View.spectrum K W.poly true z true).eval t := by
    rw [spectrum_gap,hT]
    exact le_add_of_nonneg_left (W.spectrum_nonneg _ _ _ _ hp)
  refine ⟨⟨A,L,M,hl,ev true (evenWidth K),D K true,X₀.leadingCoeff,m,F.leadingCoeff,
    -(H K true true).coeff 3,px,hm,pf,neg_pos.mpr (H_top K _ W.stable _),top,pos,
    W.even_width _,W.odd_width _,D_degree _ _,zero K,?_,hf,hh,
    eq _ (R.root_even true 2 rfl),eq _ (R.root_even true 4 rfl),low true,low false⟩,rfl,rfl,rfl,rfl⟩
  intro t
  rw [he,line]
  ring

end
end SPR.N8.Vertical
