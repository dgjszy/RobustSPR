import SPR.N9.Limit.Direction

/-!
# Ten different finite positions without transversality or a generic perturbation
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

theorem sign_unique {p q : Bool} {x : ℝ} (h : Signed p x) (k : Signed q x) : p = q := by
  cases p <;> cases q
  · rfl
  · exact (lt_asymm (show x < 0 from h) k).elim
  · exact (lt_asymm (show 0 < x from h) k).elim
  rfl

private theorem flip_inj {a b : Bool} (h : (!a) = (!b)) : a = b := by
  cases a <;> cases b <;> simp_all

namespace Run

variable (u : Run K b)

theorem equal_up {i j : Fin 10} (h : u.t i = u.t j) : u.d.chart.up i = u.d.chart.up j := by
  have he := u.X_sign i
  have ho := u.C_sign i
  have hh := u.H_sign i
  rw [X₀,h] at he
  rw [C₀,h] at ho
  have h₁ : u.ec i = u.ec j := flip_inj (sign_unique he (u.X_sign j))
  have h₂ : u.oc i = u.oc j := flip_inj (sign_unique ho (u.C_sign j))
  rw [H₀,h,h₁,h₂] at hh
  have h₃ := sign_unique hh (u.H_sign j)
  revert h₃
  generalize u.ec j = a, u.d.chart.up i = c, u.d.chart.up j = d
  cases a <;> cases c <;> cases d <;> decide

/-- Adjacent contacts cannot coalesce, including at zero. -/
theorem strictMono : StrictMono u.t := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  apply lt_of_le_of_ne (u.mono Fin.castSucc_lt_succ.le)
  intro h
  have he := u.equal_up h
  rw [Fin.val_castSucc,Fin.val_succ,Chart.up_step] at he
  cases h₁ : u.d.chart.up i.val <;> simp [h₁] at he

theorem later (i : Fin 10) (hi : 0 < i) : 0 < u.t i :=
  (u.nonneg 0).trans_lt (u.strictMono hi)

theorem initial_zero (i : Fin 10) (h : u.t i = 0) : i = 0 :=
  le_antisymm (le_of_not_gt (fun hi ↦ (u.later i hi).ne' h)) (Fin.zero_le i)

end Run

end
end SPR.N9.Limit

