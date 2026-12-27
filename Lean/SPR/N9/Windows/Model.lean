import SPR.N9.Windows.Purchase

/-!
# Reduction to the shared real-variable obstruction

Remove exactly three prescribed double factors from the low sheet
and two from the high sheet. Higher multiplicities are permitted.
-/

namespace SPR.N9.Windows.Data

open Polynomial SPR.General.RadiusBound SPR.N8.Infinity Ratio

variable {D : Data} {L : Layout} (f : D.Fits L) (h : D.Valid)

include f h

private theorem low :
    ∃ U, Sheet U 1 ∧ ∀ x, (D.sheet false false).eval x =
      (x-L.a)^2 * (x-L.f)^2 * (x-L.s)^2 * U.eval x := by
  have hr : StrictMono ![L.a,L.f,L.s] := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact L.ai.trans (L.iv.trans (L.vq.trans L.qf))
    exact L.fr.trans L.rs
  have hp (i : Fin 3) : 0 < ![L.a,L.f,L.s] i := L.a_pos.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 3) : (D.sheet false false).eval (![L.a,L.f,L.s] i) = 0 := by
    fin_cases i
    · exact f.za
    · exact f.zf
    exact f.zs
  obtain ⟨U,hu,hs⟩ := Sheet.divide (m := 1) (h.spectrum _ _) hr.injective hp hz
  refine ⟨U,hs,fun x ↦ ?_⟩
  rw [hu,eval_mul,eval_pow,eval_nodeProduct,Fin.prod_univ_three,mul_pow,mul_pow]
  rfl

private theorem high :
    ∃ V, Sheet V 3 ∧ ∀ x, (D.sheet true false).eval x =
      (x-L.b)^2 * (x-L.c)^2 * V.eval x := by
  have hr : StrictMono ![L.b,L.c] := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    exact L.bm.trans L.mc
  have hp (i : Fin 2) : 0 < ![L.b,L.c] i :=
    (L.i_pos.trans L.ib).trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 2) : (D.sheet true false).eval (![L.b,L.c] i) = 0 := by
    fin_cases i
    · exact f.zb
    exact f.zc
  obtain ⟨V,hv,hs⟩ := Sheet.divide (m := 3) (h.spectrum _ _) hr.injective hp hz
  refine ⟨V,hs,fun x ↦ ?_⟩
  rw [hv,eval_mul,eval_pow,eval_nodeProduct,Fin.prod_univ_two,mul_pow]
  rfl

theorem physical : Nonempty Physical := by
  obtain ⟨U,hU,hu⟩ := low f h
  obtain ⟨V,hV,hv⟩ := high f h
  refine ⟨⟨L,fun x ↦ (D.sheet false false).eval x,fun x ↦ (D.sheet true false).eval x,
    U,V,D.first,D.mass,-D.G.leadingCoeff,mass_pos f h,(f.one h).lead,hU.degree,hV.degree,
    h.first,hU.nonneg,hV.nonneg,h.d,h.pos _ L.v_pos,hu,hv,?_,fun _ hx ↦ common f h hx,
    fun _ hx ↦ left f h hx,fun _ hx ↦ right f h hx⟩⟩
  intro x
  simp only [sheet,eval_add,eval_mul,first,eval_sub,(f.one h).factor,Layout.g]
  ring

end SPR.N9.Windows.Data
