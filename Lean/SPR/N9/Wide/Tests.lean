import SPR.N9.Wide.Sample

/-!
# The two mass inequalities and one common interior parameter
-/
namespace SPR.N9.Wide
noncomputable section

/-- The late-root charge at the third upper-even contact. -/
def rate (w x : ℝ) := x / (1 + w*x)
def span (G : Geometry) :=
  rate G.w G.d + rate G.w G.y + (G.a-G.w)*rate G.w G.d*rate G.w G.y

theorem rate_pos {w x : ℝ} (hw : 0 < w) (hx : 0 < x) : 0 < rate w x :=
  div_pos hx (add_pos zero_lt_one (mul_pos hw hx))

theorem span_pos (G : Geometry) : 0 < span G :=
  add_pos (add_pos (rate_pos G.wp G.dp) (rate_pos G.wp G.yp))
    (mul_pos (mul_pos (sub_pos.mpr G.wa) (rate_pos G.wp G.dp)) (rate_pos G.wp G.yp))

/-- Necessary conditions from one chart. No optimizing frequency is fixed. -/
structure Tests (G : Geometry) (σ : ℝ) : Prop extends Early G where
  more : span G < G.m0
  pos : 0 < σ
  lt : σ < 1
  lower : G.g*G.D*(G.m+(1-G.m)/G.k)^2 < G.H*(G.δ+G.V+G.m*G.F*G.ψ σ)
  upper : 27/4*G.g*(1-G.z*G.H)*G.t*G.J*G.δ < G.F*G.H*G.l₀*(1-G.b)*(G.P σ)^3
  raw : G.g*(1-G.z*G.H)*G.t*G.J*G.δ < G.F*G.H*G.l₀*(1-G.b)*(G.k^2*(G.P σ-G.k))
  window : ∀ β : ℝ, 0 < β → β < 1 → 0 < rhs G.v (G.P σ) β ∧
    27/4*(G.θ*(1+β*G.δ/(G.m*G.F))*(1-β)*(1-β*G.t)^4)*(2-β*G.v)^2 <
      (rhs G.v (G.P σ) β)^3

theorem joint {G : Geometry} (Q : Tail G) [Q.toShape.Tight] (A : Q.Readings)
    (E : Early G) (H : span G < G.m0) : Tests G Q.σ :=
  ⟨E,H,Q.toShape.σp,Q.toShape.σ1,Q.first A,Q.second A,Q.raw A,fun _ hp hu => Q.test_all A hp hu⟩

namespace Tests
variable {G : Geometry} {σ : ℝ} (A : Tests G σ)
include A

theorem spend :
    span G + G.H/(G.m*G.l₀)*(1+(G.a-G.b)*span G) ≤ G.B^2/G.z := by
  have hb := G.bp
  have hl := G.lp'
  have hu := G.up
  have he : G.H/(G.m*G.l₀) = G.q/G.b := by
    unfold Geometry.H Geometry.m
    field_simp
  rw [he]
  have h : G.z*(G.m0+G.q/G.b*(1+(G.a-G.b)*G.m0)) < G.B :=
    sub_pos.mp (G.offset_identity.trans_gt
      (mul_pos (mul_pos G.zp G.m0p) (sub_pos.mpr G.B1)))
  rw [le_div_iff₀ G.zp,mul_comm _ G.z]
  have hs : G.B ≤ G.B^2 := by rw [pow_two]; exact le_mul_of_one_le_left G.Bp.le G.B1.le
  refine le_trans ?_ (h.le.trans hs)
  exact mul_le_mul_of_nonneg_left (add_le_add A.more.le (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left A.more.le (sub_nonneg.mpr G.ba.le)) _)
    (div_pos G.qp G.bp).le)) G.zp.le

theorem gain :
    (1-G.i)/G.i * (span G+G.H/(G.m*G.l₀)*(1+(G.a-G.b)*span G)) ≤ G.amp :=
  mul_le_mul_of_nonneg_left A.spend (div_pos (sub_pos.mpr G.i1) G.ip).le

theorem short : G.z * span G < 1 :=
  (mul_lt_mul_of_pos_left A.more G.zp).trans G.m0z

theorem kP : G.k < G.P σ := lt_add_of_pos_right _ (mul_pos G.vp A.pos)
theorem Pbound : G.P σ ≤ 1 + G.v :=
  add_le_add G.kl.le (mul_lt_of_lt_one_right G.vp A.lt).le

theorem scaled :
    27 * (G.amp*(1-G.z*G.H)*G.l₀*G.J) * (G.t*G.δ) <
      4 * (G.F*G.H*(1-G.b)) * (G.P σ)^3 := by
  apply lt_of_mul_lt_mul_left _ G.lp'.le
  have h := A.upper
  unfold Geometry.g at h
  linarith only [h]

theorem scaled_raw :
    G.amp*(1-G.z*G.H)*G.l₀*G.J * (G.t*G.δ) <
      G.F*G.H*(1-G.b)*G.k^2 * (G.P σ-G.k) := by
  apply lt_of_mul_lt_mul_left _ G.lp'.le
  have h := A.raw
  unfold Geometry.g at h
  linarith only [h]

end Tests

namespace Early

variable {G : Geometry} (E : Early G)
include E

theorem small : G.w < 2/3 := by
  have hw := mul_lt_mul_of_pos_right (lt_mul_of_one_lt_right G.wp G.rate_gt) G.ip
  have he := mul_lt_mul_of_pos_right
    ((mul_lt_of_lt_one_left E.alpha_pos G.mu1).trans (G.alpha1.trans (by norm_num : (1:ℝ)<2))) (sub_pos.mpr G.wa)
  have ht : G.w*G.b < 2*(1-G.w)*G.b := calc
    _ < G.w*G.i := mul_lt_mul_of_pos_left G.bi G.wp
    _ < _ := (hw.trans E.linear).trans
      (mul_lt_mul_of_pos_right (he.trans (by linarith only [G.a1])) G.bp)
  linarith only [lt_of_mul_lt_mul_right ht G.bp.le]

theorem V₃ : G.V < 3 := by
  rw [Geometry.V,div_lt_iff₀ (mul_pos G.bp (sub_pos.mpr G.w1))]
  linarith only [mul_lt_mul_of_pos_left E.small G.bp,G.wb]

theorem secondary : G.F < G.μ + (1-(1-G.b)*G.μ)*G.V := by
  have hb := G.bp
  have hw := sub_pos.mpr G.w1
  have hc := sub_pos.mpr G.c1
  have hh : G.c-G.w < (G.b-G.w)*(1-G.c)*G.μ := by
    apply lt_of_mul_lt_mul_left _ G.ap.le
    linarith only [E.chord_bound,mul_pos (mul_pos (mul_pos (sub_pos.mpr G.wb)
      (sub_pos.mpr G.a1)) G.cp) E.μp]
  unfold Geometry.F Geometry.U Geometry.V
  field_simp
  linarith only [hh]

theorem tariff :
    G.w * ((1-G.μ)/(G.b*G.μ) + 1/G.a) * ((G.i-G.w)/(G.b-G.w)) <
    G.alpha * (1-G.w/G.a) := by
  have hp := E.μp
  have hb := G.bp
  have ha := G.ap
  have hw := sub_pos.mpr G.wb
  field_simp
  linarith only [mul_lt_mul_of_pos_left E.main hb,
    congrArg (fun x => G.w*x*(G.i-G.w)) G.mu_eq]

theorem full_rate :
    G.V*((1-G.μ)/G.μ*(G.i/G.b)+(G.i+G.b*G.z*G.alpha)/G.a) < G.alpha := by
  have hp := E.μp
  have hb := G.bp
  have ha := G.ap
  have hw := sub_pos.mpr G.w1
  unfold Geometry.V
  field_simp
  have ht := mul_lt_mul_of_pos_right E.linear hb
  have h : G.w*(G.a*(1-G.μ)+G.b*G.μ)*G.i < G.μ*G.alpha*(G.a-G.w)*G.b^2 := by
    rw [← G.mu_eq]
    linarith only [ht]
  unfold Geometry.a at *
  linarith only [h]

end Early

end
end SPR.N9.Wide
