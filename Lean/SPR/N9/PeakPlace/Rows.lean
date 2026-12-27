import SPR.N9.PeakPlace.Shift

/-!
# Relative derivatives of the physical spectra and each ordinary width term
-/
namespace SPR.N9.PeakPlace
noncomputable section

open PeakCone PeakJet SPR.N8 SPR.N8.TailPeak Polynomial

namespace Place
variable (P : Place)

theorem main_info :
    Relative P.t P.model.first P.model.second P.S
      (P.S P.t * P.model.rate) (P.S P.t * (2*P.model.curve)) := by
  have hl : Log P.t (fun z => z+P.Λ) P.ν (P.ν^2) := by
    have hh := Log.line ((neg_neg_of_pos P.Λp).trans P.tp).ne
    simpa only [sub_neg_eq_add,ν] using hh
  have h := (((Log.line P.xt.ne).mul (Log.line P.yt.ne)).sq.mul
    ((Log.line P.τt.ne).sq.mul P.residual)).mul hl
  apply Relative.of_log h
  · simp only [Factors.rate,Factors.first,model,u]
    ring
  · simp only [Factors.curve,Factors.second,model,u]
    ring

theorem even_info (i : Fin 5) :
    Relative P.t P.model.first P.model.second (P.even i)
      (P.even i P.t * (-P.model.l-P.model.pace i))
      (P.even i P.t * (2*P.model.evenFee i)) := by
  have h := ((((Log.line P.rt.ne).mul (Log.line P.st.ne)).mul (Log.line P.ht.ne)).mul
    (P.final_line P.tl)).mul (Log.power P.tp i.val)
  apply Relative.of_log (h.times (P.E i))
  · simp only [Model.pace,Model.p,e,Factors.first,Model.gap,model,u,m,
      Nat.cast_sub (by omega : i.val ≤ 4),Nat.cast_ofNat]
    ring
  · simp only [Model.evenFee,Model.bend,Model.p,e,Factors.second,model,u,m,
      Nat.cast_sub (by omega : i.val ≤ 4),Nat.cast_ofNat]
    ring

theorem odd_info (i : Fin 4) :
    Relative P.t P.model.first P.model.second (P.odd i)
      (P.odd i P.t * P.model.oddRate i)
      (P.odd i P.t * (-2*P.model.oddFee i)) := by
  have h := (((((Log.id P.tp).mul (Log.line P.ct.ne)).mul (Log.line P.dt.ne)).mul
    (Log.line P.jt.ne)).mul (P.final_line P.tz)).mul (Log.power P.tp i.val)
  apply Relative.of_log (h.times (P.D i))
  · simp only [Model.oddRate,Factors.first,model,u,n,Nat.cast_sub (by omega : i.val ≤ 3),
      Nat.cast_ofNat]
    ring
  · simp only [Model.oddRate,Model.oddFee,Factors.second,model,u,n,
      Nat.cast_sub (by omega : i.val ≤ 3),Nat.cast_ofNat]
    ring

end Place
end
end SPR.N9.PeakPlace
