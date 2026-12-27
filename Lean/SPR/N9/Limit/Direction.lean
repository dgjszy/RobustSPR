import SPR.N9.Limit.Contact
import SPR.N9.Limit.Divided
import SPR.N9.Limit.True

/-!
# Signs pass to finite limits and exclude a second zero position
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

private theorem sign_limit {p : Bool} {f : ℕ → ℝ} {x : ℝ}
    (ht : Tendsto f atTop (𝓝 x)) (hs : ∀ j, Signed p (f j)) (hn : x ≠ 0) :
    Signed p x := by
  cases p
  · have h : ∀ j, f j < 0 := hs
    exact lt_of_le_of_ne (le_of_tendsto ht (Eventually.of_forall fun j ↦ (h j).le)) hn
  have h : ∀ j, 0 < f j := hs
  exact lt_of_le_of_ne (ge_of_tendsto ht (Eventually.of_forall fun j ↦ (h j).le)) hn.symm

namespace Run

variable (u : Run K b)

abbrev ec (i : Fin 10) := choice false (u.d.cell i)
abbrev oc (i : Fin 10) := choice true (u.d.cell i)
abbrev X₀ (i : Fin 10) := (u.P false).eval (u.t i)
abbrev C₀ (i : Fin 10) := (u.P true).eval (u.t i)
abbrev H₀ (i : Fin 10) := (u.A true (u.oc i)).eval (u.t i)

def mark (j : ℕ) (i : Fin 10) : Mark (u.s j).R (u.d.cell i) (u.d.chart.up i) :=
  ⟨i,(u.s j).live i,by rw [u.repeats],by rw [u.repeats]⟩

theorem H_sign_of_ne (i : Fin 10) (hn : u.H₀ i ≠ 0) :
    Signed ((!u.ec i) == u.d.chart.up i) (u.H₀ i) :=
  sign_limit (u.tend_A (u.tend_t i) true (u.oc i))
    (fun j ↦ (u.mark j i).odd_sign _ rfl) hn

theorem X_sign_of_ne (i : Fin 10) (hn : u.X₀ i ≠ 0) :
    Signed (!u.ec i) (u.X₀ i) :=
  sign_limit (u.tend_P (u.tend_t i) false) (fun j ↦ (u.mark j i).sign false) hn

theorem c_pos : 0 < (u.P true).eval 0 := by
  change 0 < (oddAxis u.weak).eval 0
  rw [← coeff_zero_eq_eval_zero,coeff_oddAxis,pow_zero,one_mul]
  exact u.ref.inner_pos.1

theorem x_nonneg : 0 ≤ (u.P false).eval 0 := by
  have hh := u.nonneg_S true false 0 le_rfl
  rw [S,spectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X,zero_mul,zero_mul,add_zero] at hh
  exact nonneg_of_mul_nonneg_left hh u.high_pos

theorem x_first (ht : u.t 0 = 0) : 0 < (u.P false).eval 0 := by
  have ho : 0 < u.H₀ 0 := by rw [H₀,ht]; exact u.odd_pos _
  have hh := u.H_sign_of_ne 0 ho.ne'
  have he : choice false (u.d.cell 0) = false := by
    rw [u.positive] at hh
    change Signed ((!u.ec 0) == true) (u.H₀ 0) at hh
    change u.ec 0 = false
    cases h : u.ec 0
    · rfl
    rw [h] at hh
    exact (ho.not_gt hh).elim
  have hz := u.lower_tight (i := 0) he
  rw [lower,eval_add,eval_mul,eval_mul,ht] at hz
  apply lt_of_le_of_ne u.x_nonneg
  intro h
  rw [← h,zero_mul,zero_add] at hz
  exact (mul_pos u.c_pos (u.odd_pos _)).ne' hz

theorem X_ne (i : Fin 10) : u.X₀ i ≠ 0 := by
  rcases (u.nonneg i).eq_or_lt with hz|hp
  · have ht : u.t 0 = 0 := le_antisymm ((u.mono (Fin.zero_le i)).trans_eq hz.symm)
      (u.nonneg 0)
    rw [X₀,← hz]
    exact (u.x_first ht).ne'
  exact (u.axis_ne hp (u.tight i)).1

theorem C_ne (i : Fin 10) : u.C₀ i ≠ 0 := by
  rcases (u.nonneg i).eq_or_lt with hz|hp
  · rw [C₀,← hz]; exact u.c_pos.ne'
  exact (u.axis_ne hp (u.tight i)).2

theorem X_sign (i : Fin 10) : Signed (!u.ec i) (u.X₀ i) := u.X_sign_of_ne i (u.X_ne i)
theorem C_sign (i : Fin 10) : Signed (!u.oc i) (u.C₀ i) :=
  sign_limit (u.tend_P (u.tend_t i) true) (fun j ↦ Shift.odd_sign (u.mark j i)) (u.C_ne i)

theorem H_sign (i : Fin 10) :
    Signed ((!u.ec i) == u.d.chart.up i) (u.H₀ i) :=
  u.H_sign_of_ne i (u.H_ne (u.tight i) (u.X_ne i))

end Run

end
end SPR.N9.Limit

