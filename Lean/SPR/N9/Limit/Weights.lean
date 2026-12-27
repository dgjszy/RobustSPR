import SPR.N9.Limit.Row

/-!
# One positive vector for all ten columns on the singular face
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Run

variable (u : Run K b)

/-- These are the limiting model's barycentric weights. There is no claim
that the unscaled weights of the translated boxes converge to them. -/
def mass (i : Fin 10) : ℝ :=
  (-1) / (u.height i * nodeDenominator u.t i)

theorem mass_pos (i : Fin 10) : 0 < u.mass i := by
  have h₁ := u.alternate i
  have h₂ := signed_nodeDenominator_pos u.strictMono i
  have hp : 0 < (-1 : ℝ) ^ i.val * u.height i *
      ((-1 : ℝ) ^ (10 - 1 - i.val) * nodeDenominator u.t i) := mul_pos h₁ h₂
  rw [mul_mul_mul_comm,← pow_add,show i.val + (10 - 1 - i.val) = 9 by omega] at hp
  norm_num at hp
  exact div_pos_of_neg_of_neg (by norm_num) hp

def read (p q : ℝ[X]) (i : Fin 10) :=
  u.entryF i * p.eval (u.t i) + u.entryH i * q.eval (u.t i)

theorem reading (p q : ℝ[X]) (i : Fin 10) :
    u.read p q i = u.height i * (u.P false * q - u.P true * p).eval (u.t i) := by
  rw [read,u.row_F,u.row_H,eval_sub,eval_mul,eval_mul,X₀,C₀]
  ring

theorem balance {p q : ℝ[X]} (hp : p.natDegree ≤ 4) (hq : q.natDegree ≤ 4) :
    ∑ i, u.mass i * u.read p q i = 0 := by
  let D := u.P false * q - u.P true * p
  have hd : D.natDegree ≤ 8 := (natDegree_sub_le ..).trans
    (max_le ((natDegree_mul_le ..).trans (Nat.add_le_add (u.degree _) hq))
      ((natDegree_mul_le ..).trans (Nat.add_le_add (u.degree _) hp)))
  have hr (i : Fin 10) :
      u.mass i * u.read p q i = -(D.eval (u.t i) / nodeDenominator u.t i) := by
    rw [mass,u.reading]
    have ha := (u.height_sign i).ne
    have hn := nodeDenominator_ne_zero u.strictMono.injective i
    dsimp only [D]
    field_simp
  simp_rw [hr]
  rw [Finset.sum_neg_distrib,sum_eval_div_nodeDenominator u.strictMono.injective hd,neg_zero]

theorem binding {p q : ℝ[X]} (hp : p.natDegree ≤ 4) (hq : q.natDegree ≤ 4)
    (hr : ∀ i, 0 ≤ u.read p q i) (i : Fin 10) : u.read p q i = 0 := by
  have hs := Finset.sum_eq_zero_iff_of_nonneg
    (s := (Finset.univ : Finset (Fin 10))) (f := fun j ↦ u.mass j * u.read p q j)
    (fun j _ ↦ mul_nonneg (u.mass_pos j).le (hr j))
  exact (mul_eq_zero.mp ((hs.mp (u.balance hp hq)) i (Finset.mem_univ _))).resolve_left
    (u.mass_pos i).ne'

end Run
end
end SPR.N9.Limit

