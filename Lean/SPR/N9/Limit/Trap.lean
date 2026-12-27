import SPR.N9.Limit.True

/-!
# Every translated true root remains in its original closed band
-/

namespace SPR.N9.Limit

noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport
open Set Filter
open scoped Topology

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

variable {J : Box 9} {c r : ℝ}

private theorem root_match (h : J.Stable) (e v : Bool) (x : Fin 4 → ℝ)
    (hm : StrictMono x) (hz : ∀ i, (edge J e v).eval (x i) = 0) :
    x = root h e v := by
  have hn := (edge_lead h e v).ne'
  have hf := factor_of_distinct_roots (leadingCoeff_ne_zero.mp hn)
    ((edge_degree h e v).le) x hm.injective hz
  apply (hm.range_inj (root_order h e v)).mp
  ext a
  have he := congrArg (eval a) hf
  simp only [eval_C_mul,eval_prod,eval_sub,eval_X,eval_C] at he
  have h₁ : (edge J e v).eval a = 0 ↔ a ∈ Set.range x := by
    rw [he,mul_eq_zero,or_iff_right hn,Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ,true_and,Set.mem_range,sub_eq_zero,eq_comm]
  rw [← h₁,root_value h,mul_eq_zero,or_iff_right hn,Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ,true_and,Set.mem_range,sub_eq_zero]
  exact exists_congr (fun _ ↦ eq_comm)

def interval (h : Reference K b) (e : Bool) (k : Fin 4) :=
  Icc (root h.stable e (early k) k) (root h.stable e (!early k) k)

theorem interval_order (h : Reference K b) {e : Bool} {i j : Fin 4} {x y : ℝ}
    (hx : x ∈ interval h e i) (hy : y ∈ interval h e j) (hij : i < j) : x < y :=
  hx.2.trans_lt ((separate h.stable e _ _ hij).trans_le hy.1)

theorem root_in_band (h : Reference K b) (hj : J.Stable)
    (hc : 0 ≤ c) (ha : c ≤ start h) (hr : 0 ≤ r) (hu : r ≤ 1)
    (he : ∀ e v, edge J e v = axisEnd K c r e v)
    (e v : Bool) (k : Fin 4) : root hj e v k + c ∈ interval h e k := by
  let a := corner (Transport.box K hc hr) v v
  have hh : trapped K c a := trap h.stable hc hr hu (corner_mem _ _ _)
  choose x hx hz using root_inside h ha hh e
  have hi (i) : x i + c ∈ interval h e i :=
    ⟨sub_le_iff_le_add.mp (hx i).1,le_sub_iff_add_le.mp (hx i).2⟩
  have hm : StrictMono x := by
    intro i j hij
    exact lt_of_add_lt_add_right (interval_order h (hi i) (hi j) hij)
  have heq : x = root hj e v := by
    apply root_match hj e v x hm
    intro i
    rw [he,← physical h.stable hc hr]
    exact hz i
  rw [← heq]
  exact hi k

namespace Run

variable (u : Run K b)

theorem center_in (e v : Bool) (k : Fin 4) : u.z e v k + u.α ∈ interval u.base e k := by
  have hh := root_in_band u.base u.Jstable le_rfl u.ap.le u.hr.1 u.hr.2
    (physical u.base.stable _ _) e v k
  rwa [z,sub_add_cancel,← add_zero (root u.Jstable e v k)]

theorem center_unique (e v : Bool) (k : Fin 4) {x : ℝ}
    (hf : (u.A e v).eval x = 0) (hx : x + u.α ∈ interval u.base e k) :
    x = u.z e v k := by
  rw [u.A_eval] at hf
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp
    ((mul_eq_zero.mp hf).resolve_left (edge_lead u.Jstable _ _).ne')
  have h := u.center_in e v i
  rw [← sub_eq_zero.mp hi] at h
  rcases lt_trichotomy i k with h₁|h₁|h₁
  · exact (lt_irrefl _ (interval_order _ h hx h₁)).elim
  · exact h₁ ▸ sub_eq_zero.mp hi
  exact (lt_irrefl _ (interval_order _ hx h h₁)).elim

end Run
end
end SPR.N9.Limit

