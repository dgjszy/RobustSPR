import SPR.N8.Lower44.Chord

/-!
# Placing the physical contact pair on the peak frame
-/

namespace SPR.N8.Lower44

open Polynomial

noncomputable section

open General General.RadiusBound TailPeak Five View

variable {K : Box 8} {W : Witness K} {o : Bool}
  {t a u v x y m p : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o true t a u v x y m p)

def frame (N : Normal W o (place R h)) : Frame := by
  have hm := (last_contacts R h).1
  have hp := (last_contacts R h).2
  rw [N.right] at hm hp
  refine Frame.ofCubic (place R h) N.L (D K o) (ev o (evenWidth K)) N.γ N.δ N.gp N.dp (D_degree _ _)
    (W.odd_width o) (W.even_width o) ?_ (fun z hz => nonneg_of_mul_nonneg_right
      ((N.left z).symm.trans_ge (W.spectrum_nonneg _ _ _ z hz)) N.sp)
    (fun z hz => nonneg_of_mul_nonneg_right
      ((N.right z).symm.trans_ge (W.spectrum_nonneg _ _ _ z hz)) N.sp)
    ((mul_eq_zero.mp hm).resolve_left N.sp.ne') ((mul_eq_zero.mp hp).resolve_left N.sp.ne')
  apply (R.compare o m 5).1.mpr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cm,_⟩ := h
  rw [cm]
  decide

theorem chord (N : Normal W o (place R h)) :
    let F := frame R h N
    F.m * F.p < F.h * F.l := product R h (frame R h N) rfl

end
end SPR.N8.Lower44
