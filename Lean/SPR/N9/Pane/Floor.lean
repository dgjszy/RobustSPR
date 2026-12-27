import SPR.N9.Pane.Debit

/-!
# Coupled lower bounds from the same principal charge
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44

theorem balance {G : Geometry} {σ : ℝ} (A : Tests G σ) :
    (1-G.i)*principal G ≤ G.z*(G.i*(G.H*due G σ)) := by
  have hh := mul_lt_mul_of_pos_left (first_charge A) (mul_pos G.zp G.ip)
  have he : G.z*G.i*(G.amp*principal G) = G.B^2*((1-G.i)*principal G) := by
    unfold Geometry.amp
    have hz := G.zp
    have hi := G.ip
    field_simp
  rw [he,mul_assoc G.z] at hh
  exact (le_mul_of_one_le_left (mul_pos (sub_pos.mpr G.i1) (principal_pos G)).le G.base.le).trans
    hh.le

theorem solo {G : Geometry} {σ : ℝ} (A : Tests G σ) : principal G ≤ G.i*(G.H*due G σ) := by
  apply le_of_mul_le_mul_left _ G.zp
  exact (mul_le_mul_of_nonneg_right (show G.z ≤ 1-G.i by linarith only [G.ia])
    (principal_pos G).le).trans (balance A)

theorem fraction {G : Geometry} {σ : ℝ} (A : Tests G σ) {x : ℝ} (hx : 0 ≤ x)
    (he : x ≤ principal G) : x/(x+G.z*(G.H*due G σ)) ≤ G.i := by
  rw [div_le_iff₀ (add_pos_of_nonneg_of_pos hx (mul_pos G.zp (mul_pos G.Hp (due_pos G σ))))]
  linarith only [balance A,mul_le_mul_of_nonneg_left he (sub_pos.mpr G.i1).le]

end
end SPR.N9.Pane
