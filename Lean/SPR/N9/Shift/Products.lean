import SPR.N9.Shift.Data

/-!
# Products at the actual scale in a shifted chart

The weak cubic retains its own leading coefficient. Only the fourth
coefficient of the weak quartic enters the top of a spectrum.
-/

namespace SPR.N9.Shift

open Polynomial SPR.General.RadiusBound Bands Ratio

variable {D : Data} {r : ℕ} {up down : Bool} {x y : ℝ}

theorem factor {n : ℕ} {f : Fin n → ℝ} {p : ℝ[X]} (ho : Function.Injective f)
    (hd : p.natDegree ≤ n) (he : ∀ i, p.eval (f i) = 0) :
    p = C (p.coeff n) * nodeProduct f := by
  obtain ⟨q,hq⟩ := nodeProduct_dvd ho he
  have h₀ : q.natDegree ≤ 0 := quotient_degree hd hq
  have hm : (nodeProduct f).natDegree = n := by rw [nodeProduct_degree,Fintype.card_fin]
  have hn := (nodeProduct_monic f).coeff_natDegree
  rw [hm] at hn
  have hc : p.coeff n = q.coeff 0 := by
    have ht := coeff_mul_add_eq_of_natDegree_le hm.le h₀
    rw [hn,one_mul] at ht
    rw [hq]
    exact ht
  rw [hc,← eq_C_of_natDegree_le_zero h₀,mul_comm,hq]

namespace Data.Valid

variable (h : D.Valid)

include h

theorem edge_factor (e u : Bool) :
    D.A e u = C ((D.A e u).coeff 4) * nodeProduct (D.z e u) :=
  factor (show StrictMono (D.z e u) from fun _ _ ↦ h.upper e u).injective (h.deg e u) (h.root e u)

theorem edge_eval (e u : Bool) (t : ℝ) :
    (D.A e u).eval t = (D.A e u).coeff 4 *
      ((t-D.z e u 0)*(t-D.z e u 1)*(t-D.z e u 2)*(t-D.z e u 3)) := by
  have he := congrArg (eval t) (h.edge_factor e u)
  simpa only [eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four] using he

theorem hi_order : StrictMono ![D.w 2,D.w 4,D.w 6,D.w 8] :=
  quartet (h.mono 2 4 (by decide) (by decide) (by decide))
    (h.mono 4 6 (by decide) (by decide) (by decide))
    (h.mono 6 8 (by decide) (by decide) (by decide))

theorem lo_order : StrictMono ![D.w 3,D.w 5,D.w 7] := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact h.mono 3 5 (by decide) (by decide) (by decide)
  exact h.mono 5 7 (by decide) (by decide) (by decide)

theorem hi_roots (i : Fin 4) : (D.P true).eval (![D.w 2,D.w 4,D.w 6,D.w 8] i) = 0 := by
  fin_cases i
  · exact h.weak true 2 (by decide) (by decide) (by decide)
  · exact h.weak true 4 (by decide) (by decide) (by decide)
  · exact h.weak true 6 (by decide) (by decide) (by decide)
  exact h.weak true 8 (by decide) (by decide) (by decide)

theorem lo_roots (i : Fin 3) : (D.P false).eval (![D.w 3,D.w 5,D.w 7] i) = 0 := by
  fin_cases i
  · exact h.weak false 3 (by decide) (by decide) (by decide)
  · exact h.weak false 5 (by decide) (by decide) (by decide)
  exact h.weak false 7 (by decide) (by decide) (by decide)

theorem hi_eval (t : ℝ) :
    (D.P true).eval t = (D.P true).coeff 4 *
      ((t-D.w 2)*(t-D.w 4)*(t-D.w 6)*(t-D.w 8)) := by
  have he := congrArg (eval t) (factor h.hi_order.injective h.hi h.hi_roots)
  simpa only [eval_mul,eval_C,eval_nodeProduct,Fin.prod_univ_four] using! he

theorem lo_factor :
    D.P false = C ((D.P false).coeff 3) *
      ((X - C (D.w 3)) * (X - C (D.w 5)) * (X - C (D.w 7))) := by
  have he := factor h.lo_order.injective h.lo h.lo_roots
  simpa only [nodeProduct,Fin.prod_univ_three] using! he

theorem lead_eq (u v : Bool) :
    (D.Q u v).coeff 8 = (D.P true).coeff 4 * (D.A true v).coeff 4 := by
  rw [Data.Q,coeff_add,coeff_eq_zero_of_natDegree_lt
    ((natDegree_mul_le.trans (Nat.add_le_add h.lo (h.deg false u))).trans_lt (by decide)),
    zero_add,show 8 = 4+4 from rfl,coeff_mul_add_eq_of_natDegree_le h.hi (h.deg true v)]

end Data.Valid
end SPR.N9.Shift

