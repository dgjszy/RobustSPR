import SPR.N9.Wide.Budget
import SPR.N8.Twin.Factor
import SPR.N8.Scale44.Transport

/-!
# Two early contacts and the third reading with a remote pair
-/
namespace SPR.N9.Wide
noncomputable section

open SPR.N8 SPR.N8.Bridge112

/-- No ordering between the two remote true edges is needed here. -/
structure Stage extends Distances where
  z : ℝ
  J : SPR.N8.Twin.Pair
  o : ℝ
  Λ : ℝ
  lz : P.l < z
  nz : P.n < z
  lo : P.l < o
  radius : 2*J.m*P.h*P.j < J.p*(P.h+P.j)
  refined : P.low P.a < P.low P.w
  Λp : 0 < Λ

namespace Stage

variable (B : Stage)

def S (t : ℝ) :=
  ((t - B.P.x) * (t - B.P.z)) ^ 2 * ((t - B.P.τ) ^ 2 * (B.J.val t * (B.P.g * (t + B.Λ))))
def X (t : ℝ) := (B.P.r - t) * (B.P.s - t) * (B.P.h - t) * (B.P.l - t)
def F (t : ℝ) := (t - B.P.ρ) * (t - B.P.f) * (B.P.γ - t) * (B.P.δ - t)
def T (t : ℝ) := B.P.T t * (B.z - t)
def H (t : ℝ) := B.P.H t * (B.o - t)

/-- All identities are normalized by the leading coefficient of the upper even product. -/
structure Source where
  E : ℝ → ℝ
  D : ℝ → ℝ
  e : ℝ
  diff : HasDerivAt D e B.P.w
  ep : 0 ≤ e
  smooth : Differentiable ℝ E
  monoE : ∀ {x y}, 0 < x → x ≤ y → E x ≤ E y
  monoD : ∀ {x y}, 0 < x → x ≤ y → D x ≤ D y
  eq : ∀ t, B.S t + B.X t * E t = B.P.E t - B.T t * B.H t
  weak : ∀ t, 0 < t → 0 ≤ B.S t - B.T t * D t
  firstEq : B.P.E B.P.a = B.T B.P.a * B.H B.P.a
  secondEq : B.P.E B.P.b = B.T B.P.b * B.H B.P.b
  thirdEq : B.P.E B.P.w = B.T B.P.w * (B.H B.P.w + D B.P.w)
  nonneg : ∀ t, 0 < t → 0 ≤ B.P.E t - B.T t * (B.H t + D t)

theorem wz : B.P.w < B.z := B.P.wl.trans B.lz
theorem wo : B.P.w < B.o := B.P.wl.trans B.lo
theorem dz : B.P.δ < B.z := B.P.dn.trans B.nz
theorem Tw : 0 < B.T B.P.w := mul_pos B.P.Tw (sub_pos.mpr B.wz)

end Stage

namespace Stage

variable (B : Stage)

def size (t : ℝ) := (B.z - t) * (B.o - t)

def shape (t : ℝ) := B.P.shape t / B.size t

theorem size_pos {t : ℝ} (ht : t ≤ B.P.w) : 0 < B.size t :=
  mul_pos (sub_pos.mpr (ht.trans_lt B.wz)) (sub_pos.mpr (ht.trans_lt B.wo))

theorem factor {t : ℝ} (ha : B.P.a ≤ t) (hw : t ≤ B.P.w) :
    B.shape B.P.a * (B.P.gain t * B.P.ratio t) ≤ B.shape t := by
  have hp := B.size_pos hw
  have hh : B.size t ≤ B.size B.P.a :=
    mul_le_mul (sub_le_sub_left ha _) (sub_le_sub_left ha _)
      (sub_pos.mpr (hw.trans_lt B.wo)).le (sub_pos.mpr (B.P.aw.trans B.wz)).le
  have hz := mul_pos B.P.shape_a (mul_pos (B.P.gain_pos ha hw) (B.P.ratio_pos hw))
  rw [shape,shape,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_left hz.le hp hh).trans
    (div_le_div_of_nonneg_right (B.P.factor ha hw) hp.le)

variable (A : B.Source)
def U := (B.H B.P.w + A.D B.P.w) / (B.P.M B.P.w * (B.o - B.P.w))

include A

theorem shape_a_eq : B.shape B.P.a * (B.P.ρ - B.P.a) = (B.P.c - B.P.a) * (B.P.η - B.P.a) := by
  have hh := A.firstEq
  unfold Positions.E T H Positions.T Positions.H at hh
  rw [shape,Positions.shape,div_div,div_mul_eq_mul_div,div_eq_iff
    (mul_pos (mul_pos (B.P.posB B.P.ap B.P.aw.le) (B.P.posM B.P.aw.le))
      (B.size_pos B.P.aw.le)).ne']
  unfold size
  linear_combination -hh

theorem shape_b_eq : B.shape B.P.b * (B.P.b - B.P.ρ) = (B.P.c - B.P.b) * (B.P.b - B.P.η) := by
  have hh := A.secondEq
  unfold Positions.E T H Positions.T Positions.H at hh
  rw [shape,Positions.shape,div_div,div_mul_eq_mul_div,div_eq_iff
    (mul_pos (mul_pos (B.P.posB B.P.bp B.P.bw.le) (B.P.posM B.P.bw.le))
      (B.size_pos B.P.bw.le)).ne']
  unfold size
  linear_combination hh

theorem shape_w_eq : B.shape B.P.w * (B.P.w - B.P.ρ) = (B.P.w - B.P.c) * B.U A := by
  have hh := A.thirdEq
  unfold Positions.E T Positions.T at hh
  rw [shape,Positions.shape,div_div,div_mul_eq_mul_div,div_eq_iff
    (mul_pos (mul_pos (B.P.posB B.P.wp le_rfl) B.P.Mw) (B.size_pos le_rfl)).ne',U]
  have h := B.P.Mw
  have h₁ := sub_pos.mpr B.wo
  unfold size
  field_simp
  linear_combination hh

theorem Upos : 0 < B.U A := div_pos
  (pos_of_mul_pos_right (A.thirdEq.symm.trans_gt B.P.Ew) B.Tw.le)
  (mul_pos B.P.Mw (sub_pos.mpr B.wo))

end Stage

namespace Stage

variable (B : Stage)

variable (A : B.Source)
include A

theorem shape_a_gt : B.P.c - B.P.a < B.shape B.P.a := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr B.P.ar).le
  rw [B.shape_a_eq A]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right B.P.re _) (sub_pos.mpr (B.P.ab.trans B.P.bc))

theorem shape_b_lt : B.shape B.P.b < B.P.c - B.P.b := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (B.P.re.trans B.P.eb)).le
  rw [B.shape_b_eq A]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left B.P.re _) (sub_pos.mpr B.P.bc)

omit A in
theorem ratio_lt : (B.P.w - B.P.b) / (B.P.w - B.P.a) < B.P.ratio B.P.b := by
  rw [Positions.ratio,div_lt_div_iff₀ (sub_pos.mpr B.P.aw) (sub_pos.mpr (B.P.aw.trans B.P.wf))]
  linarith only [mul_pos (sub_pos.mpr B.P.ab) (sub_pos.mpr B.P.wf)]

omit A in
private theorem product {a b c d : ℝ} (h : a < b) (k : c < d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : a * c < b * d :=
  (mul_le_mul_of_nonneg_right h.le hc).trans_lt (mul_lt_mul_of_pos_left k (ha.trans_lt h))

/-- Two readings of the same upper even root. -/
theorem chord :
    B.P.gain B.P.b * ((B.P.w - B.P.b) / (B.P.w - B.P.a)) < (B.P.c - B.P.b) / (B.P.c - B.P.a) := by
  rw [lt_div_iff₀ (sub_pos.mpr (B.P.ab.trans B.P.bc)),mul_comm _ (B.P.c - B.P.a)]
  refine lt_trans ?_ ((B.factor B.P.ab.le B.P.bw.le).trans_lt (B.shape_b_lt A))
  exact product (B.shape_a_gt A)
    (mul_lt_mul_of_pos_left B.ratio_lt (B.P.gain_pos B.P.ab.le B.P.bw.le))
    (sub_pos.mpr (B.P.ab.trans B.P.bc)).le
    (mul_pos (B.P.gain_pos B.P.ab.le B.P.bw.le)
      (div_pos (sub_pos.mpr B.P.bw) (sub_pos.mpr B.P.aw))).le

/-- Reading at w with the very same second upper root. -/
theorem toll :
    (B.P.w - B.P.η) * (B.P.c - B.P.a) * B.P.gain B.P.w / ((B.P.w - B.P.c) * (B.P.w - B.P.a)) <
    B.U A * (1 / (B.P.f - B.P.w) + 1 / (B.P.w - B.P.a)) := by
  have ha := sub_pos.mpr B.P.aw
  have hf := sub_pos.mpr B.P.wf
  have hc := sub_pos.mpr B.P.cw
  have he := sub_pos.mpr B.P.ew
  have hg := B.P.gain_pos B.P.aw.le le_rfl
  have hd := sub_pos.mpr (B.P.aw.trans B.P.wf)
  have h :
      (B.P.w - B.P.η) * ((B.P.c - B.P.a) * (B.P.gain B.P.w * B.P.ratio B.P.w)) <
      (B.P.w - B.P.c) * B.U A := by
    rw [← B.shape_w_eq A,mul_comm (B.shape _)]
    exact product (sub_lt_sub_left B.P.re _)
      ((mul_lt_mul_of_pos_right (B.shape_a_gt A)
        (mul_pos hg (B.P.ratio_pos le_rfl))).trans_le (B.factor B.P.aw.le le_rfl))
      he.le (mul_pos (sub_pos.mpr (B.P.ab.trans B.P.bc)) (mul_pos hg (B.P.ratio_pos le_rfl))).le
  unfold Positions.ratio at h
  field_simp at h ⊢
  linarith only [h]


end Stage

end
end SPR.N9.Wide
