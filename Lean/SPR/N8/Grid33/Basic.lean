import SPR.N8.Packet.Widths
import SPR.N8.Five.Roots

/-!
# The two boundary words and the axes on the physical frequency scale
-/

namespace SPR.N8.Grid33

noncomputable section

open Polynomial General General.RadiusBound Five


/-- The only remaining repeated cuts under consideration. -/
def pair (c : ℕ × ℕ) := c = (3,6) ∨ c = (2,6)

variable {K : Box 8} {u : Shift.Run K}

theorem saturated (hc : pair u.cuts) : u.cuts ∈ Shift.Run.saturated := by
  rcases hc with hh|hh <;> rw [hh] <;> decide

theorem ends (hc : pair u.cuts) : 0 < u.P.eval 0 ∧ 0 < u.top :=
  u.both_ends (saturated hc)

theorem lowerForm (u : Shift.Run K) : Form 4 1 (fun t => u.A.eval t) :=
  ⟨u.A,Shift.even_degree _ _ _ _,Shift.even_top _ _ _ _,fun _ => rfl⟩

theorem upperForm (u : Shift.Run K) : Form 4 1 (fun t => u.F.eval t) :=
  ⟨u.F,Shift.even_degree _ _ _ _,Shift.even_top _ _ _ _,fun _ => rfl⟩

theorem evenForm (u : Shift.Run K) : Form 4 u.top (fun t => u.P.eval t) :=
  ⟨u.P,evenAxis_degree_le (natDegree_numeratorPoly_le _),u.top_P,fun _ => rfl⟩

theorem oddForm (u : Shift.Run K) : Form 3 (u.Q.coeff 3) (fun t => u.Q.eval t) :=
  Form.poly u.Q_degree.le

/-- The leading coefficient can be read even for a quartic whose
first zero is at the origin. -/
theorem quartic {a x y z w : ℝ} {f : ℝ → ℝ} (h : Form 4 a f)
    (hx : f x = 0) (hy : f y = 0) (hz : f z = 0) (hw : f w = 0)
    (hxy : x < y) (hyz : y < z) (hzw : z < w) :
    ∀ t, f t = a * ((x-t)*(y-t)*(z-t)*(w-t)) := by
  obtain ⟨g,⟨P,hp,rfl,hg⟩,he⟩ := Form.four (n := 0) h hx hy hz hw hxy hyz hzw
  intro t
  rw [he,hg,eval_eq_sum_range' (show P.natDegree < 1 by omega)]
  simp only [Finset.range_one,Finset.sum_singleton,pow_zero,mul_one]
  ring

/-- A cubic with positive constant is given a positive amplitude
when its three factors are written as root minus argument. -/
theorem cubic {a x y z : ℝ} {f : ℝ → ℝ} (h : Form 3 a f) (hc : 0 < f 0)
    (hx : f x = 0) (hy : f y = 0) (hz : f z = 0)
    (hp : 0 < x) (hxy : x < y) (hyz : y < z) :
    0 < -a ∧ ∀ t, f t = -a * ((x-t)*(y-t)*(z-t)) := by
  have hf (t : ℝ) : f t = -a * ((x-t)*(y-t)*(z-t)) := by
    rw [h.cubic hx hy hz hxy hyz]
    ring
  refine ⟨?_,hf⟩
  rw [hf,sub_zero,sub_zero,sub_zero] at hc
  exact pos_of_mul_pos_left hc (mul_pos (mul_pos hp (hp.trans hxy))
    ((hp.trans hxy).trans hyz)).le

/-- A positive leading coefficient and a negative value past the
third zero locate the last zero without a limiting argument. -/
theorem last {a x y z w : ℝ} {f : ℝ → ℝ} (h : Form 4 a f) (ha : 0 < a)
    (hx : f x = 0) (hy : f y = 0) (hz : f z = 0) (hw : f w < 0)
    (hxy : x < y) (hyz : y < z) (hzw : z < w) :
    ∃ t, w < t ∧ f t = 0 := by
  obtain ⟨g,hg,he⟩ := Form.three (n := 1) h hx hy hz hxy hyz
  have hn : g w < 0 := by
    rw [he] at hw
    exact neg_of_mul_neg_right hw (mul_pos (mul_pos (sub_pos.mpr (hxy.trans (hyz.trans hzw)))
      (sub_pos.mpr (hyz.trans hzw))) (sub_pos.mpr hzw)).le
  refine ⟨-g 0/a,?_,?_⟩
  · rw [lt_div_iff₀ ha]
    linarith only [hg.affine w,hn]
  · rw [he,hg.affine (-g 0/a),mul_div_cancel₀ _ ha.ne',neg_add_cancel,mul_zero]

end
end SPR.N8.Grid33
