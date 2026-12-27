import SPR.N9.Pane.Direction

/-!
# The signed slope charge with no positive lower cutoff on i
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44

def plus (G : Geometry) := G.δ*max 0 (1-3*G.i)/(G.i/G.b)
def minus (G : Geometry) := G.δ*G.b*max 0 (3-1/G.i)

theorem net (G : Geometry) :
    plus G - minus G = G.m*(G.t/G.i-3*G.t) := by
  have ht := G.te
  rw [G.m_eq,mul_comm] at ht
  have hi := G.ip
  have hb := G.bp
  unfold plus minus
  rcases le_total (3*G.i) 1 with h | h
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left
      (sub_nonpos.mpr ((le_div_iff₀ hi).mpr h))]
    field_simp
    linarith only [ht,congrArg (fun x => G.i*x) ht]
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right
      (sub_nonneg.mpr ((div_le_iff₀ hi).mpr h))]
    field_simp
    linarith only [ht,congrArg (fun x => G.i*x) ht]

theorem net_charge (G : Geometry) (σ : ℝ) :
    G.m*G.ψ σ ≤ max 0 (G.m*max 0 (2*G.P σ-1)+plus G-minus G) := by
  rw [add_sub_assoc,net,Geometry.ψ]
  rcases le_total (2*G.P σ+G.t/G.i-(1+3*G.t)) 0 with h | h
  · rw [max_eq_left h,mul_zero]
    exact le_max_left _ _
  · rw [max_eq_right h]
    refine le_trans ?_ (le_max_right _ _)
    linarith only [mul_le_mul_of_nonneg_left (le_max_right 0 (2*G.P σ-1)) G.mp.le]

theorem lowPenalty {i : ℝ} {a : ℕ} (h : Lo a i) (hi : 0 < i) :
    Lo (3*unit-Cell.limit 3 unit a) (max 0 (3-1/i)) := by
  have he : min 3 (1/i)*i ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hi.le).trans_eq (div_mul_cancel₀ _ hi.ne')
  have hu := ceiling Hi.one h (le_min (by norm_num : (0:ℝ) ≤ 3) (one_div_pos.mpr hi).le)
    (by simpa only [Nat.cast_ofNat] using (min_le_left 3 (1/i)) :
      min 3 (1/i) ≤ ((3:ℕ):ℝ)) he
  have ht := Lo.one.times 3
  norm_num at ht
  refine (ht.sub hu (min_le_left _ _)).to ?_
  rcases le_total 3 (1/i) with hy | hy
  · rw [min_eq_left hy,sub_self]
    exact le_max_left _ _
  · rw [min_eq_right hy]
    exact le_max_right _ _

end
end SPR.N9.Pane
