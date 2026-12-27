import SPR.N9.Pane.Cost
import SPR.N9.Pane.Gain

/-!
# The full principal charge and a second lower bound at small i
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44

def correction (G : Geometry) := G.m+(1-G.m)/G.k
def principal (G : Geometry) := G.l₀^2 * G.D * correction G ^ 2

theorem m₁ (G : Geometry) : G.m ≤ 1 := by
  rw [← G.m_eq]
  exact sub_le_self _ (mul_pos (sub_pos.mpr G.b1) G.δp).le

theorem correct (G : Geometry) : 1 ≤ correction G := by
  unfold correction
  have hh := le_div_self (sub_nonneg.mpr (m₁ G)) G.kp G.kl.le
  linarith only [hh]

theorem d_bound (G : Geometry) : G.b < G.D := by
  have hl : G.l₀ < 1 := by
    rw [← G.l_eq]
    exact sub_lt_self _ (mul_pos (sub_pos.mpr G.b1) (sub_pos.mpr G.J1))
  have hu : max 0 (1-2*G.b-G.l₀) ≤ 1-G.l₀ :=
    max_le (sub_pos.mpr hl).le (by linarith only [G.bp])
  have hv := pow_le_pow_left₀ (le_max_left _ _) hu 2
  unfold Geometry.D
  have hh : G.b < G.l₀ :=
    lt_add_of_pos_right _ (mul_pos (sub_pos.mpr G.b1) G.Jpos)
  linarith only [hh,hv]

theorem principal_pos (G : Geometry) : 0 < principal G :=
  mul_pos (mul_pos (sq_pos_of_pos G.lp') (G.bp.trans (d_bound G)))
    (sq_pos_of_pos (zero_lt_one.trans_le (correct G)))

theorem first_charge {G : Geometry} {σ : ℝ} (A : Tests G σ) :
    G.amp*principal G < G.H*due G σ := by
  rw [principal,← mul_assoc,← mul_assoc]
  exact A.lower

theorem small_charge {G : Geometry} {σ : ℝ} (A : Tests G σ) :
    (1-G.i)*G.top < G.i*due G σ := by
  have hu : G.g*G.b < G.H*due G σ := by
    refine lt_trans ?_ A.lower
    refine (mul_lt_mul_of_pos_left (d_bound G) G.gp).trans_le ?_
    exact le_mul_of_one_le_right (mul_pos G.gp (G.bp.trans (d_bound G))).le
      (one_le_pow₀ (correct G))
  have hc : (1-G.i)*(G.H*G.top/G.b) ≤ G.g*G.i :=
    (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (G.lower_pos.le.trans G.lower_ge)) (sub_pos.mpr G.i1).le).trans A.g₃
  rw [← mul_div_assoc,div_le_iff₀ G.bp] at hc
  apply lt_of_mul_lt_mul_left _ G.Hp.le
  linarith only [hc,mul_lt_mul_of_pos_left hu G.ip]

end
end SPR.N9.Pane
