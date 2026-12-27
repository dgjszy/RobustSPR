import SPR.N8.Infinity.Cubic
import SPR.N8.Infinity.Quartic

/-!
# Last pair of weak roots in both infinity orientations

The weak middle root forces the upper quartic negative between two
positive readings. Exhausting the four quartic roots makes it positive
at the last root of the first cubic. The strict sheet reading now puts
that root before the last root of the other cubic.
-/

namespace SPR.N8.Infinity

open Polynomial Set SPR.General View

noncomputable section

variable {K : Box 8} {b : ℝ[X]} {p q : ℕ} (S : FiniteSystem K b .infinity p q)

include S
theorem second_positive (d : Bool) {x : ℝ} (hx : 0 < x) :
    0 < (secondWidth K d).eval x := by
  cases d
  · change 0 < (X * oddWidth K).eval x
    rw [eval_mul,eval_X]
    exact mul_pos hx (parity_widths_pos S.bands.stable S.failed hx).2
  · have hi := inv_pos.mpr hx
    have he := reflected ((evenWidth_degree K).trans (by decide : 3 ≤ 4)) hi
    rw [inv_inv] at he
    exact he.trans_gt (mul_pos (pow_pos hx _) (parity_widths_pos S.bands.stable S.failed hi).1)

/-- The sheet value at a first-axis root is a strictly positive product. -/
theorem root_product (u : Bool) {x : ℝ} (hx : 0 < x)
    (hz : (G b (turnGrid p)).eval x = 0) :
    0 < (B b (turnGrid p)).eval x * (T K (turnGrid p) u).eval x := by
  have hp := strictAtRoot S (turnGrid p) false u hx (.inl hz)
  rwa [sheet,eval_add,eval_mul,eval_mul,hz,zero_mul,zero_add] at hp

/-- The second cubic is determined by any three roots in the prescribed windows. -/
theorem second_three {r t τ : ℝ}
    (hr : r ∈ Ioo (point S 2) (point S 3)) (ht : t ∈ Ioo (point S 4) (point S 5))
    (hτ : τ ∈ Ioo (point S 6) (point S 7))
    (zr : (B b (turnGrid p)).eval r = 0) (zt : (B b (turnGrid p)).eval t = 0)
    (zτ : (B b (turnGrid p)).eval τ = 0) : Three (B b (turnGrid p)) r t τ :=
  Three.of_roots (cubics (seven S) _).2
    ((hr.2.trans (ordered S (by decide : (3 : Fin 8) < 4))).trans ht.1)
    (ht.2.trans (ordered S (by decide : (5 : Fin 8) < 6))) hτ.1 zr zt zτ
    (axisSigns S 6).2

/-- Two full intervals where the upper second endpoint is positive. -/
theorem upper_positive :
    let U := T K (turnGrid p) true
    (∀ x ∈ Icc (point S 0) (point S 3), 0 < U.eval x) ∧
    (∀ x ∈ Icc (point S 4) (point S 7), 0 < U.eval x) := by
  let d := turnGrid p
  let U := T K d true
  obtain ⟨_,⟨v,hv,zv⟩,_,⟨r,hr,zr⟩,⟨t,ht,zt⟩,⟨τ,hτ,zτ⟩⟩ := cubicRoots S
  have hn := (second_three S hr ht hτ zr zt zτ).middle (hr.2.trans hv.1) (hv.2.trans ht.1)
  have hm : U.eval v < 0 :=
    ((mul_pos_iff.mp (root_product S true ((point_pos S 3).trans hv.1) zv)).resolve_left
      (fun h ↦ hn.not_gt h.1)).2
  have ha : 0 < U.eval (point S 0) := by
    have hg := second_positive S d (point_pos S 0)
    rw [← (gaps K d).2,eval_sub] at hg
    exact lt_trans (show 0 < (T K d false).eval (point S 0) from quarticSigns S 0)
      (sub_pos.mp hg)
  have he := ends S.bands.stable d true
  obtain ⟨l,A,R,C,hl,hA,hR,hC,hf⟩ := he.split (point_pos S 0)
    (ordered S (by decide : (0 : Fin 8) < 3)).le hv.1 le_rfl hv.2
    (ordered S (by decide : (4 : Fin 8) < 7)).le ha (quarticSigns S 3) hm hm
    (quarticSigns S 4) (quarticSigns S 7)
  exact ⟨fun _ hx ↦ he.positive hf (.inl ⟨hl.2.trans_le hx.1,hx.2.trans_lt hA.1⟩),
    fun _ hx ↦ he.positive hf (.inr ⟨hR.2.trans_le hx.1,hx.2.trans_lt hC⟩)⟩

/-- Strict order of the two roots in the final common open interval.
No root selection or extra genericity assumption is required. -/
theorem last_pair_order {ρ τ : ℝ}
    (hρ : ρ ∈ Ioo (point S 6) (point S 7))
    (hτ : τ ∈ Ioo (point S 6) (point S 7))
    (hg : (G b (turnGrid p)).eval ρ = 0)
    (hk : (B b (turnGrid p)).eval τ = 0) : ρ < τ := by
  obtain ⟨_,_,_,⟨r,hr,zr⟩,⟨t,ht,zt⟩,_⟩ := cubicRoots S
  have hp := (upper_positive S).2 ρ
    ⟨((ordered S (by decide : (4 : Fin 8) < 6)).trans hρ.1).le,hρ.2.le⟩
  have hb := pos_of_mul_pos_left (root_product S true ((point_pos S 6).trans hρ.1) hg) hp.le
  exact (second_three S hr ht hτ zr zt hk).before
    ((ht.2.trans (ordered S (by decide : (5 : Fin 8) < 6))).trans hρ.1) hb

end
end SPR.N8.Infinity
