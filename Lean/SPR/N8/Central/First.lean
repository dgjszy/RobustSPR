import SPR.N8.Central.Placement
import SPR.N8.Central.Readings

/-!
# The early product comparison

Cancel the two contact values, retaining the last upper odd root
as an independent factor.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open General General.RadiusBound Middle Chord View

variable {K : Box 8} (W : Witness K) {o : Bool} {a b u v x y : Fin W.chart.rows}

theorem first_bound (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v x y) :
    EarlyBound (place W R h) (View.spectrum K W.poly o false true) := by
  let A := place W R h
  let B := W.band o
  let Q := od o (oddAxis W.poly)
  let f := Chord.dist A.a A.b
  have hh₀ := h
  obtain ⟨_,_,_,_,_,_,_,ca,cb,_,_,_,_,sa,sb,_,_,_,_⟩ := hh₀
  obtain ⟨_,qa,za,ea⟩ := W.second_row o a ca
  obtain ⟨_,qb,zb,eb⟩ := W.second_row o b cb
  have ha : 0 < (H K o true).eval A.a := by
    have hh := W.actual_odd o a
    rw [ca,sa] at hh
    exact hh
  have hb : (H K o true).eval A.b < 0 := by
    have hh := W.actual_odd o b
    rw [cb,sb] at hh
    exact hh
  obtain ⟨hf,ht⟩ := early_cancel A.ap A.bp (W.even_width o) A.ab ea eb za zb
    ha.ne' hb.ne qa.ne qb.ne
  apply le_of_mul_le_mul_right _ hf
  refine le_trans ?_ ht
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_pos A.bp A.ap).le
  have hq : Q ≠ 0 := by
    intro hh
    exact qa.ne (by change Q.eval A.a = 0; simp [hh])
  have h₁ : B 1 true < B 2 true := W.band_lt o (by decide)
  have h₂ : B 3 true < B 4 true := W.band_lt o (by decide)
  have h₃ : B 5 true < B 6 true := W.band_lt o (by decide)
  have h₄ : B 2 true < A.b := by
    have e := W.band_cmp o b 2
    dsimp only at e
    rw [cb,sb] at e
    exact e.1.mpr (by decide)
  have f₁ := left A.ab (show B 0 true ≤ A.c from R.band_le _ _ rfl) A.ca
  have f₂ := inside A.aξ h₁.le h₄
  have f₃ := right A.ab (A.bu.trans (A.ui.trans (A.iβ.trans h₂)))
    (show B 4 true ≤ A.j from R.band_le _ _ rfl)
  have f₄ := right A.ab A.bu (A.ui.trans A.iβ).le
  have f₅ := right A.ab (A.bu.trans A.uv) A.vd.le
  have f₆ := (dist_small A.ab (A.bx.trans (A.xy.trans (A.yN.trans h₃)))).2.le
  have hf' : f (B 0 true)*f (B 2 true)*f (B 4 true)*f A.u*f A.v*f A.N*f (B 6 true) ≤
      f A.c*f A.ξ*f A.j*f A.β*f A.d*f A.N*1 := by
    gcongr
    all_goals first | assumption | unfold f Chord.dist; positivity
  have hr := ratio_triple hq (od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _)))
    (R.root_mono o (by decide : (1 : Fin 7) < 3)) (R.root_mono o (by decide : (3 : Fin 7) < 5))
    (R.root_odd _ _ rfl) (R.root_odd _ _ rfl) (R.root_odd _ _ rfl) A.a A.b
  rw [W.ratio_even,W.ratio_odd,hr]
  dsimp only [f,B,A,place] at hf' ⊢
  convert hf' using 1 <;> ring

end
end SPR.N8.Central
