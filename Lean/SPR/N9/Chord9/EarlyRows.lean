import SPR.N9.Chord9.EarlyScale

/-!
# The actual two early equalities on the free side

The first equality uses polynomial cancellation before evaluation. In
particular the first node may be zero. The next node is strictly positive.
-/

noncomputable section
namespace SPR.N9.Chord9.Free
open Pencil Pencil.Middle Split Bands Polynomial SPR.General.RadiusBound

variable (M : Face)

abbrev a := M.t 0
abbrev b := M.t 1
abbrev η := (H M).α
abbrev I := (H M).i
abbrev K := (E M).k
abbrev N := (E M).n
abbrev γ := (E M).γ

theorem ar : a M < r M := M.right 0 1 (by decide) (by decide)
theorem rb : r M < b M := M.left 1 1 (by decide) (by decide)
theorem bR : b M < R M := M.before 1 (tp M 1 (by decide)) false 0 (by decide)
theorem Rη : R M < η M := M.bands false true true false 0 0 (by decide)
theorem ηe : η M < e M := (H M).ar
theorem bc : b M < c M := M.right 1 2 (by decide) (by decide)
theorem ab : a M < b M := M.strict (by decide : (0 : Fin 10) < 1)
theorem bz : b M < z M := (bc M).trans ((cP M).trans (E M).si)
theorem zI : z M < I M := (ig M).trans (H M).si

/-- The divided even block is cubic also at the origin. -/
theorem divided (t : ℝ) :
    M.G.eval t = (E M).κ * ((t - z M) * (t - K M) * (t - N M)) := by
  have hf : M.G = C (E M).κ * ((X - C (z M)) * (X - C (K M)) * (X - C (N M))) := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
    rw [← M.low,edge_factor,nodeProduct,Fin.prod_univ_four,M.z0,map_zero,sub_zero]
    change C (E M).κ * (X * (X - C (z M)) * (X - C (K M)) * (X - C (N M))) = _
    ring
  rw [hf]
  simp

def core (t : ℝ) :=
  (c M - t) * (l M - t) * (η M - t) * (I M - t) * (k M - t)

def atA (t : ℝ) :=
  (r M - t) * (s M - t) * (h M - t) * (E M).κ * (z M - t) * (K M - t) * (N M - t)

def atB (t : ℝ) :=
  (t - r M) * (s M - t) * (h M - t) * (R M - t) * (P M - t) * (γ M - t)

/-- The odd product has exactly the same high factors at both points. -/
theorem odd (t : ℝ) :
    (M.D.P true).eval t * (M.D.A true false).eval t =
      po M * core M t * numerator M t := by
  rw [weak_eval,edge_eval,M.monic,one_mul]
  change po M * ((t - c M) * (t - l M) * (t - w M 6) * (t - w M 8)) *
    ((t - η M) * (t - I M) * (t - k M) * (t - n M)) = _
  rw [← neg_sub (c M),← neg_sub (l M),← neg_sub (w M 6),← neg_sub (w M 8),
    ← neg_sub (η M),← neg_sub (I M),← neg_sub (k M),← neg_sub (n M)]
  simp only [core,numerator,mul_neg,neg_mul,neg_neg,mul_assoc,mul_left_comm,mul_comm]

theorem first_eq :
    pe M * atA M (a M) * (w M 7 - a M) = po M * core M (a M) * numerator M (a M) := by
  have ht : (M.D.P false * M.G + M.D.P true * M.D.A true false).eval (a M) = 0 :=
    M.lower 0 (by decide)
  rw [eval_add,eval_mul,eval_mul,odd,divided,weak_eval] at ht
  have he (t : ℝ) :
      pe M * ((t - r M) * (t - s M) * (t - h M) * (t - w M 7)) *
        ((E M).κ * ((t - z M) * (t - K M) * (t - N M))) =
      -(pe M * atA M t * (w M 7 - t)) := by
    rw [← neg_sub (r M),← neg_sub (s M),← neg_sub (h M),← neg_sub (w M 7),
      ← neg_sub (z M),← neg_sub (K M),← neg_sub (N M)]
    simp only [atA,mul_neg,neg_mul,neg_neg,mul_assoc,mul_left_comm,mul_comm]
  change pe M * ((a M - r M) * (a M - s M) * (a M - h M) * (a M - w M 7)) * _ +
    po M * core M (a M) * numerator M (a M) = 0 at ht
  rw [he] at ht
  exact (neg_add_eq_zero.mp ht)

theorem second_eq :
    pe M * (atB M (b M) * (E M).μ * (δ M - b M)) * (w M 7 - b M) =
      po M * (b M * core M (b M)) * numerator M (b M) := by
  have ht : (M.D.Q true false).eval (b M) = 0 := M.contact 1
  rw [Normal.Data.Q,eval_add,eval_mul,eval_mul,eval_mul,eval_X,mul_assoc (b M),
    odd,weak_eval,edge_eval] at ht
  let t := b M
  change pe M * ((t - r M) * (t - s M) * (t - h M) * (t - w M 7)) *
    ((E M).μ * ((t - R M) * (t - P M) * (t - γ M) * (t - δ M))) +
    t * (po M * core M t * numerator M t) = 0 at ht
  rw [← neg_sub (s M),← neg_sub (h M),← neg_sub (w M 7),← neg_sub (R M),
    ← neg_sub (P M),← neg_sub (γ M),← neg_sub (δ M)] at ht
  simp only [mul_neg,neg_mul,neg_neg] at ht
  change pe M * (atB M t * (E M).μ * (δ M - t)) * (w M 7 - t) =
    po M * (t * core M t) * numerator M t
  simpa only [atB,mul_assoc,mul_left_comm,mul_comm] using neg_add_eq_zero.mp ht

end SPR.N9.Chord9.Free
end
