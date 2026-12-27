import SPR.N9.Middle66.Package

/-!
# The common projected variables and their strict ranges
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

def L₀ (G : Gaps) := r G.ℓ-r G.w+2*r G.i
def J (G : Gaps) := r G.q
def W (G : Gaps) := r G.ω
def Z (G : Gaps) := r G.Y
def C (G : Gaps) := r G.H
def dt (G : Gaps) := r (G.q+t G) - J G
def budget (q : ℝ) := q*(1-q)/(1+q)
def threshold (G : Gaps) := 2*Z G-C G+13*time G/5+dt G-J G

theorem tp (G : Gaps) : 0 < t G := add_pos G.gp G.ip
theorem jp (G : Gaps) : 0 < J G := r_pos G.qp G.q1
theorem zp (G : Gaps) : 0 < Z G := r_pos G.yp G.y1
theorem zw (G : Gaps) : Z G < W G := r_lt G.yo G.op
theorem dp (G : Gaps) : 0 < G.δ := sub_pos.mpr ((div_lt_one G.hp).mpr G.yh)
theorem delta_Y (G : Gaps) : G.H*(1-G.δ) = G.Y := by
  rw [δ,sub_sub_cancel,mul_div_cancel₀ _ G.hp.ne']

include S

theorem t1 : G.q+t G < 1 := t_small S.toSource

theorem dl : G.δ < t G*(5/7+G.V) := by
  have h : G.δ < t G*(G.V+G.Y) := S.early
  exact h.trans (mul_lt_mul_of_pos_left (by linarith only [S.height,G.yh]) (tp G))

theorem half : G.δ < 1/2 := by
  unfold δ
  have h : 1/2 < G.Y/G.H := (lt_div_iff₀ G.hp).mpr
    (by linarith only [Short66.largeY S.toSource])
  linarith only [h]

theorem height : C G < 5/2 := by
  rw [C,r,div_lt_iff₀ (sub_pos.mpr G.h1)]
  linarith only [S.height]

theorem delta_bound : dt G + J G < S.a₀ := by simpa only [dt,sub_add_cancel] using S.step

theorem gamma_low :
    threshold G + 2*(W G-Z G) < gamma G S.a₀ := by
  change 2*Z G-C G+13*time G/5+dt G-J G+2*(W G-Z G) <
    2*W G-C G+13*time G/5+S.a₀-2*J G
  linarith only [delta_bound S]

end
end SPR.N9.Low66
