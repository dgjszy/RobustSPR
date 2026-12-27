import SPR.N9.Neg66.Menu

/-!
# Two marginal prices at the same actual gain
-/
namespace SPR.N9.Neg66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Low66
variable {G : Gaps} (S : Model G)
variable (hn : gamma G S.a₀ ≤ 0)

include S hn

theorem combine :
    ∃ j : Bool, G.a*(1-G.q^2) < eps S*K j G.q G.ω G.i G.V G.a + eps S*(G.a*(1-G.q^2)) := by
  let p := pi G.q G.ω G.i G.V G.a
  obtain ⟨j,h₀,h₁⟩ : ∃ j : Bool, 2*G.q ≤ (if j then p else 2*G.q) ∧
      p ≤ (if j then p else 2*G.q) := by
    rcases le_total (2*G.q) p with h|h
    · exact ⟨true,h,le_rfl⟩
    exact ⟨false,le_rfl,h⟩
  let z := if j then p else 2*G.q
  have ht : 0 < z := lt_of_lt_of_le (pp G) h₁
  have hh := mul_le_mul_of_nonneg_right (price_c S hn) (Short66.cp S.toSource).le
  have hq : S.κ = G.q+eps S := by unfold eps; ring
  have he := congrArg (fun a => G.a*G.q*a) hq
  have h := joint S hn
  unfold cost at h
  refine ⟨j,?_⟩
  change _ < eps S*(G.a*G.q+G.a*impact G.R-G.a*(1-G.q^2)+z)+_
  linarith only [he,h,price_g S,hh,mul_lt_mul_of_pos_right (slack S) ht,
    mul_le_mul_of_nonneg_left h₀ G.wp.le,
    mul_le_mul_of_nonneg_left h₁ (add_pos G.gp (Short66.cp S.toSource)).le]

theorem selection :
    ∃ j : Bool, 0 < K j G.q G.ω G.i G.V G.a ∧
      (1+G.q)*xi₀ G.q G.ω G.i G.V G.a < q₀ G.q G.ω G.i G.V*K j G.q G.ω G.i G.V G.a := by
  obtain ⟨j,hj⟩ := combine S hn
  let k := K j G.q G.ω G.i G.V G.a
  have hp : G.a*(1-G.q^2) < eps S/(1-eps S)*k := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (sub_pos.mpr (eu S))]
    unfold k
    linarith only [hj]
  have hs := mul_pos G.ap (sub_pos.mpr G.q1)
  have hh : 0 < G.a*(1-G.q^2) := mul_pos G.ap
    (sub_pos.mpr (by linarith only [G.q1,mul_lt_of_lt_one_right G.qp G.q1]))
  have hk := pos_of_mul_pos_right (hh.trans hp) (div_pos (ep S) (sub_pos.mpr (eu S))).le
  have hx := neg_pos.mpr (opposite S (branch S hn))
  refine ⟨j,hk,?_⟩
  apply lt_of_mul_lt_mul_left _ hs.le
  have ht := mul_lt_mul_of_pos_left (total S hn) (mul_pos hs (add_pos one_pos G.qp))
  linarith only [ht,mul_lt_mul_of_pos_right hp hx,
    mul_lt_mul_of_pos_right (signed_price S hn) hk]

end
end SPR.N9.Neg66
