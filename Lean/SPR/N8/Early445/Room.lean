import SPR.N8.Early445.Caps

/-!
# Two formulas for the same early margin
-/

namespace SPR.N8.Early445

noncomputable section

open Scale44 Shared44 Projection445 Chord445

variable {G : Geometry} (E : Early G)

def room (G : Geometry) :=
  1 - G.H - (G.m-G.z*G.H)*(G.J-G.t)/(G.a+G.z*G.J)

def ratio (G : Geometry) := G.q/G.b
def shift (G : Geometry) := (G.J-G.t)/(G.a+G.z*G.J)

theorem pos (G : Geometry) : 0 < G.a+G.z*G.J :=
  add_pos G.ap (mul_pos G.zp G.Jpos)

theorem ht (P : Profile) : P.G.H * (1-P.G.b+P.r) = P.χ * P.G.m * P.G.l₀ := by
  have hu := P.G.up
  have hz := P.G.zp
  have hs := sub_pos.mpr P.G.bs
  unfold Geometry.H Profile.χ Profile.r Geometry.q Geometry.m
  rw [show 1-P.G.b+(P.G.s-1) = P.G.s-P.G.b by ring]
  field_simp

theorem first (P : Profile) : ratio P.G = P.χ/(1-P.G.b+P.r) := by
  have hb := P.G.bp
  unfold ratio Geometry.q Profile.χ Profile.r
  rw [mul_div_assoc, mul_div_cancel_left₀ _ hb.ne',
    show 1-P.G.b+(P.G.s-1) = P.G.s-P.G.b by ring,div_div]

theorem reduction (G : Geometry) :
    room G = 1-G.q-G.m*(1+(G.a-G.b)*ratio G)*shift G := by
  have hu := G.up
  have hd := pos G
  have hb := G.bp
  unfold room shift ratio Geometry.H Geometry.m
  field_simp
  unfold Geometry.l₀ Geometry.u Geometry.a
  ring

theorem spread (G : Geometry) : G.m*(G.J-G.t) = G.J-G.l₀*G.δ := by
  have h := G.up
  unfold Geometry.m Geometry.δ
  field_simp
  unfold Geometry.l₀ Geometry.u
  ring

theorem rate_b (G : Geometry) : 1+(G.a-G.b)*(1-G.μ)/G.b = G.rate G.b := by
  have hh := G.bp
  field_simp
  linarith only [G.mu_eq]

theorem offset (G : Geometry) : G.μ ≤ room G := G.beta.le

include E

theorem amount :
    G.q + G.m*(1+(G.a-G.b)*ratio G)*shift G < 1 := by
  have hh := E.μp.trans_le (offset G)
  rw [reduction] at hh
  linarith only [hh]

end
end SPR.N8.Early445
