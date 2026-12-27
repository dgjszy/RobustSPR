import SPR.N9.Chord66.Product

/-!
# Read the exact divided value at the second contact
-/
namespace SPR.N9.Chord66
noncomputable section

open Polynomial Quartet
variable {L : Frame} {I : Plot L} {P : Bridge I} (R : Roots P)

open Filter Topology Set

variable (K : Remainder P)

theorem divide {q : ℝ[X]} (hq : ∀ t, L.Q.eval t = L.U t ^ 2 * q.eval t) :
    I.a L.v ^ 2 * q.eval L.v =
      I.b L.v ^ 2 * I.Y L.v + L.W.eval L.v * K.C L.v := by
  have hf : Continuous (fun t => I.a t ^ 2 * q.eval t) := by
    unfold Plot.a
    fun_prop
  have hg : Continuous (fun t => I.b t ^ 2 * I.Y t + L.W.eval t * K.C t) := by
    obtain ⟨p,_,_,hp⟩ := K.form
    rw [show K.C = fun t => p.eval t from funext hp]
    unfold Plot.b Plot.Y Frame.core
    fun_prop
  have he : (fun t => I.a t ^ 2 * q.eval t) =ᶠ[𝓝[>] L.v]
      (fun t => I.b t ^ 2 * I.Y t + L.W.eval t * K.C t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply mul_left_cancel₀ (pow_pos (L.late (show L.v < t from ht)) 2).ne'
    rw [mul_left_comm,← hq,K.square]
  exact tendsto_nhds_unique (((hf.tendsto L.v).mono_left nhdsWithin_le_nhds).congr' he)
    ((hg.tendsto L.v).mono_left nhdsWithin_le_nhds)

include R in
theorem loss :
    -(top (I := I) L.v)*(1/(L.l-L.v))*(1+(L.u-I.β)/(2*(L.l-L.v))) <
        (L.v-I.β)*K.C L.v := by
  have hl := (links R).bound I.βu L.uv (L.vp.trans R.pb)
    (differentiable K) (joint R K)
  have hk := sub_pos.mpr L.vl
  have hb := sub_pos.mpr (L.vp.trans R.pb)
  have h : L.l-L.v < R.b-L.v := sub_lt_sub_right R.lb _
  have h₁ := one_div_lt_one_div_of_lt hk h
  have h₂ := div_lt_div_of_pos_left (sub_pos.mpr I.βu)
    (by positivity) (mul_lt_mul_of_pos_left h (by norm_num : (0:ℝ) < 2))
  refine lt_of_lt_of_le ?_ hl
  rw [neg_mul,neg_mul,neg_mul,neg_mul,neg_lt_neg_iff]
  have := (links R).fv
  have := sub_pos.mpr I.βu
  apply mul_lt_mul_of_pos (mul_lt_mul_of_pos_left h₁ (links R).fv)
    (add_lt_add_right h₂ _) <;> positivity

end
end SPR.N9.Chord66
