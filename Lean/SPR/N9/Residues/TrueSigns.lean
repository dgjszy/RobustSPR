import SPR.N9.Residues.Order
import SPR.N9.Residues.Corners

/-!
# Evaluation rules at actual roots and contacts
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

theorem fourth (e u : Bool) {t : ℝ}
    (h : L.D.z e u 2 < t) (k : t < L.D.z e u 3) :
    (L.D.A e u).eval t < 0 := by
  have h₀ := (L.ok.upper e u (by decide : (0 : Fin 4) < 2)).trans h
  have h₁ := (L.ok.upper e u (by decide : (1 : Fin 4) < 2)).trans h
  rw [L.ok.edge_eval]
  exact mul_neg_of_pos_of_neg (L.ok.top _ _) (mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (sub_pos.mpr h₀) (sub_pos.mpr h₁)) (sub_pos.mpr h)) (sub_neg.mpr k))

theorem last (e u : Bool) {t : ℝ}
    (h : L.D.z e u 3 < t) : 0 < (L.D.A e u).eval t := by
  have h₀ := (L.ok.upper e u (by decide : (0 : Fin 4) < 3)).trans h
  have h₁ := (L.ok.upper e u (by decide : (1 : Fin 4) < 3)).trans h
  have h₂ := (L.ok.upper e u (by decide : (2 : Fin 4) < 3)).trans h
  rw [L.ok.edge_eval]
  exact mul_pos (L.ok.top _ _) (mul_pos
    (mul_pos (mul_pos (sub_pos.mpr h₀) (sub_pos.mpr h₁)) (sub_pos.mpr h₂)) (sub_pos.mpr h))

theorem spread (e : Bool) {t : ℝ} (h : 0 < t) :
    (L.D.A e false).eval t < (L.D.A e true).eval t := by
  have he := L.ok.pos e t h
  rw [Data.W,eval_sub] at he
  exact sub_pos.mp he

theorem reading (t : ℝ) :
    L.compare.eval t = Corner.mix (L.X.eval t) (t * L.C.eval t)
      (L.F.eval t) (L.F₁.eval t) (L.H.eval t) (L.H₁.eval t) := by
  simp only [compare,Corner.mix,eval_add,eval_mul,P,Q,Data.Q,eval_X]

theorem zero {r : ℕ} {up i j : Bool} (p : Pin L.D r up)
    (hi : choice false r = i) (hj : choice true r = j) :
    L.X.eval p.t * (L.D.A false i).eval p.t +
      (p.t * L.C.eval p.t) * (L.D.A true j).eval p.t = 0 := by
  simpa only [Data.Q,eval_add,eval_mul,eval_X] using p.zero i j hi hj

end Row
end
end SPR.N9.Residues
