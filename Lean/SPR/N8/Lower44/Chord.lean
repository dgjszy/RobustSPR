import SPR.N8.Lower44.Read
import SPR.N8.TailPeak.Chord

/-!
# Using the same upper corner at the last two nodes
-/

namespace SPR.N8.Lower44

open Polynomial

noncomputable section

open TailPeak Five General General.RadiusBound View Chord

variable {K : Box 8} {W : Witness K} {o : Bool}
  {t a u v x y m p : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o true t a u v x y m p)

theorem product (F : Frame) (hf : F.toLayout = place R h) : F.m * F.p < F.h * F.l := by
  let B := W.band o
  let P := ev o (evenAxis W.poly)
  let Q := od o (oddAxis W.poly)
  obtain ⟨h₁,h₂⟩ := last_contacts R h
  simp only [View.spectrum,eval_add,eval_mul,eval_X] at h₁ h₂
  have hn : P ≠ 0 := by
    intro he
    have hh := (amplitudes R h).1
    change 0 < P.leadingCoeff at hh
    simp [he] at hh
  have hq : Q ≠ 0 := by
    intro he
    have hh := W.weak_odd o t
    rw [h.2.2.2.2.2.1] at hh
    change 0 < Q.eval _ at hh
    simp [he] at hh
  have H := ratio_cancel (place R h).pm' (place R h).ppos h₁ h₂
  have f := R.four o
  rw [ratio_four hn f.degree f.rs f.sh f.hk f.first f.second f.third f.fourth,
    W.ratio_even,W.ratio_odd,ratio_triple hq
      (od_degree o (oddAxis_degree_le (natDegree_numeratorPoly_le W.cert.weak)))
      (R.root_mono o (show (1:Fin 7) < 3 by decide))
      (R.root_mono o (show (3:Fin 7) < 5 by decide))
      (R.root_odd o _ rfl) (R.root_odd o _ rfl) (R.root_odd o _ rfl)] at H
  apply F.product (a := B 0 true) (b := B 2 true) (c := B 4 true) (n := B 6 true)
    (i := B 1 true) (j := B 3 true) (k := B 5 true)
  all_goals try rw [hf]
  · exact R.le_band o (j := 0) (i := 1) true rfl
  · exact R.le_band o (j := 2) (i := 3) true rfl
  · exact R.band_le o (j := 1) (i := 0) true rfl
  · exact R.band_le o (j := 3) (i := 2) true rfl
  · exact R.band_le o (j := 5) (i := 4) true rfl
  · exact W.band_lt o (by decide)
  · have hs := W.band_cmp o m 3
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cm,_,_,_,_,_,_,_,sm,_⟩ := h
    rw [cm,sm] at hs
    exact hs.1.mpr (by decide)
  · have hs := W.band_cmp o m 5
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cm,_,_,_,_,_,_,_,sm,_⟩ := h
    rw [cm,sm] at hs
    exact hs.2.mpr (by decide)
  · exact W.band_lt o (by decide)
  · have hs := W.band_cmp o p 6
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cp,_,_,_,_,_,_,_,sp⟩ := h
    rw [cp,sp] at hs
    exact hs.1.mpr (by decide)
  · exact H

end
end SPR.N8.Lower44

