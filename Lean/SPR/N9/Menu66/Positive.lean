import SPR.N9.Menu66.Chord

/-!
# The nonpositive branch is impossible for either orientation
-/
namespace SPR.N9.Menu66
noncomputable section

open Twin66 Twin66.Gaps Low66 Late66 Middle66 Set
open Cross.Cone (N)
variable {G : Gaps}
variable (S : Model G) (hn : gamma G S.a₀ ≤ 0)

include S

omit S in
theorem lower_gain : lo G.q G.i ≤ G.a := by
  rw [lo,div_le_iff₀ G.qp,G.aq]
  exact le_add_of_nonneg_right G.Bp

theorem upper_gain : G.a < hi G.q G.ω G.i G.V := by
  have hg := gain S.toCoeffs
  unfold Gaps.R at hg
  have hr := G.vp
  have hu := G.qp
  have hp := G.op₀
  have hv := sub_pos.mpr G.iq
  rw [hi,lt_div_iff₀ (by positivity)]
  linarith only [hg,congrArg (fun x => G.V*x) G.aq]

include hn

theorem affine (D : Data G) (j : Bool) :
    D.Q*(Neg66.K j G.q G.ω G.i G.V G.a + G.a*D.e) ≤
      (1+G.q)*Neg66.xi₀ G.q G.ω G.i G.V G.a := by
  have hp : 0 < D.Q := (Neg66.qpos S hn).trans_le D.above
  obtain ⟨c,d,e,f,he,hf,hh⟩ := coefficients j (E := D.e) G.qp G.op₀ G.ip G.vp hp
  have ht (b : Bool) : 0 ≤ form c d e f (edge b G.q G.ω G.i G.V) := by
    rw [←hh,curve]
    exact sub_nonneg.mpr (D.test b j)
  have h := chord he hf (div_pos G.ip G.qp) (lower_gain (G := G)) (upper_gain S) (ht false) (ht true)
  rw [←hh] at h
  exact sub_nonneg.mp h

theorem reject : False := by
  obtain ⟨D⟩ := both S hn
  obtain ⟨j,hp,h⟩ := Neg66.selection S hn
  have he : 0 ≤ D.e := by unfold Data.e bonus; split <;> positivity
  apply h.not_ge
  refine le_trans ?_ (affine S hn D j)
  exact mul_le_mul D.above (le_add_of_nonneg_right (mul_nonneg G.ap.le he))
    hp.le ((Neg66.qpos S hn).le.trans D.above)

omit hn in
theorem positive : 2*(W G-Z G) < gamma G S.a₀ ∧ 0 < xi G (L₀ G) :=
  positive_branch S (lt_of_not_ge (reject S))

end
end SPR.N9.Menu66
