import SPR.N9.Limit.Cross
import SPR.N9.Limit.Five

/-!
# Interlacing for both opposite true channels, including the singular face
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Run

variable (u : Run K b) (h : u.Wide)

include h

theorem between_X (v : Bool) (i : Fin 4) :
    u.w (level false i) < u.z true v i ∧
    ∀ j, j < i → u.z true v j < u.w (level false i) := by
  let y : Fin 5 → ℝ := Fin.cases 0 (u.z true v)
  have hm : StrictMono y := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · exact (u.z_nonneg false v 0).trans_lt (u.true_eo v v le_rfl)
    exact u.true_sep true v v (Fin.castSucc_lt_succ (i := k))
  have hs (j : Fin 5) : Signed (j.val % 2 == 0) ((u.P false).eval (y j)) := by
    refine Fin.cases (u.wstart h false) (fun k ↦ ?_) j
    have he : (k.succ.val % 2 == 0) = early k := by fin_cases k <;> decide
    rw [he]
    exact u.wX v k
  have hp := locate (u.degree false) (u.wlead h false) (u.sorted_w h false)
    (u.w_factor h false) hm hs i
  refine ⟨hp.2,fun j hj ↦ ?_⟩
  exact (hm.monotone (show j.succ ≤ i.castSucc from hj)).trans_lt hp.1

theorem between_C (v : Bool) (i : Fin 4) :
    u.z false v i < u.w (level true i) ∧
    ∀ j, i < j → u.w (level true i) < u.z false v j := by
  let M := max (u.z false v 3) (u.w (level true 3)) + 1
  let y : Fin 5 → ℝ := Fin.lastCases M (u.z false v)
  have hu (k : Fin 4) : u.w (level true k) < M :=
    ((u.sorted_w h true).monotone (Fin.le_last k)).trans_lt
      ((le_max_right _ _).trans_lt (lt_add_one _))
  have hp : 0 < (u.P true).eval M := by
    rw [u.w_factor h true,eval_C_mul,eval_prod]
    apply mul_pos (u.wlead h true)
    apply Finset.prod_pos
    intro j _
    rw [eval_sub,eval_X,eval_C]
    exact sub_pos.mpr (hu j)
  have hm : StrictMono y := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · change y (Fin.last 3).castSucc < y (Fin.last 4)
      rw [show y (Fin.last 4) = M by simp only [y,Fin.lastCases_last],show y (Fin.last 3).castSucc =
        u.z false v 3 by simp only [y,Fin.lastCases_castSucc]; rfl]
      exact (le_max_left _ _).trans_lt (lt_add_one _)
    rw [← Fin.castSucc_succ]
    simp only [y,Fin.lastCases_castSucc]
    exact u.true_sep false v v Fin.castSucc_lt_succ
  have hs (j : Fin 5) : Signed (j.val % 2 == 0) ((u.P true).eval (y j)) := by
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [show y (Fin.last 4) = M by simp only [y,Fin.lastCases_last]]
      exact hp
    have he : (k.castSucc.val % 2 == 0) = !early k := by fin_cases k <;> decide
    rw [he,show y k.castSucc = u.z false v k by simp [y]]
    exact u.wC v k
  have ht := locate (u.degree true) (u.wlead h true) (u.sorted_w h true)
    (u.w_factor h true) hm hs i
  simp only [y,Fin.lastCases_castSucc] at ht
  refine ⟨ht.1,fun j hj ↦ ?_⟩
  have hx := ht.2.trans_le (hm.monotone (show i.succ ≤ j.castSucc from hj))
  simpa only [y,Fin.lastCases_castSucc] using hx

end Run
end
end SPR.N9.Limit

