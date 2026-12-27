import SPR.N9.Roof.Linear
import SPR.N9.Prism.Model

/-!
# Projected parameters with both ninth factors
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal
open SPR.N9.Prism (Images)

open Twin (Pair quad)

/-- Physical spectra with their independent positive affine factors.
Keep both fourth roots of the weak axes and the full width. -/
structure Model (S Q : ℝ[X]) extends Layout where
  L : Pair
  M : Pair
  E : ℝ[X]
  D : ℝ[X]
  m : ℝ
  f : ℝ
  p : ℝ
  pp : 0 < p
  fp : 0 < f
  mp : 0 < m
  U : Line
  V : Line
  z : ℝ
  lz : l < z
  δz : δ < z
  rise : (c-a)*(c-b)*(w-c)/((c-u)*(c-v)) < (d-a)*(d-b)*(w-d)/((d-u)*(d-v))
  early : L.m < a
  late : c < M.m
  outer : M.val d < M.val c
  disk : 0 ≤ (M.m - b) * (M.m - d) + M.p - M.m ^ 2
  bound : (y - d) ^ 2 * M.val c < (y - c) ^ 2 * M.val d
  ew : Middle.Width E
  dpay : ∀ x, 0 < x → 0 < D.eval x
  dmono : ∀ {x y}, 0 < x → x ≤ y → D.eval x ≤ D.eval y
  square : ∀ t, Q.eval t = U.val t * Horizontal.sq toLayout t
  ordered_factor : ∀ t, S.eval t =
    V.val t * ((u - t) ^ 2 * (v - t) ^ 2 * L.val t * M.val t)
  gap : ∀ t, S.eval t = Q.eval t+(t*m*third toLayout t)*(z-t)*D.eval t
  at_c : Q.eval c = p*f*even toLayout c*upper toLayout c
  at_d : Q.eval d = p*f*even toLayout d*upper toLayout d
  lower₀ : ∀ t, 0 < t → p*even toLayout t*E.eval t ≤ Q.eval t
  lower₁ : ∀ t, 0 < t → p*even toLayout t*E.eval t ≤ S.eval t

variable {S Q : ℝ[X]} {F : Frame}

structure View (P : Model S Q) (C : Images F) : Prop extends Projection P.toLayout F where
  first : Image P.L P.c P.d C.m C.e
  second : Image P.M P.c P.d C.n C.g

namespace Model
variable (P : Model S Q)

theorem dp : 0 < P.d := P.cp.trans P.cd

theorem pos_d : 0 < Q.eval P.d := by
  rw [P.square,Horizontal.sq]
  exact mul_pos (P.U.pos P.dp) (mul_pos (mul_pos (mul_pos
    (sq_pos_of_ne_zero (sub_ne_zero.mpr (P.ac.trans P.cd).ne))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr (P.bc.trans P.cd).ne)))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr P.toLayout.dw.ne')))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr P.dy.ne')))

theorem same_d : S.eval P.d = Q.eval P.d := by rw [P.gap]; simp [third]

theorem md : 0 < P.M.val P.d := by
  have hp := P.same_d.trans_gt P.pos_d
  rw [P.ordered_factor] at hp
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp (P.V.pos P.dp).le)
    (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (P.L.nn P.dp.le))

theorem project_pair (p : Projection P.toLayout F) : ∃ C : Images F, View P C := by
  obtain ⟨m,e,h⟩ := image P.L (Image.early_pos P.ap P.early P.ac)
    (Image.early_pos P.ap P.early (P.ac.trans P.cd))
  obtain ⟨n,g,j⟩ := image P.M (P.md.trans P.outer) P.md
  obtain ⟨ha,hb,hc,hd⟩ := h.earlier P.ap P.early P.ac P.cd
  rw [p.a] at ha hd
  have ht : 1 < g := by
    apply lt_of_pow_lt_pow_left₀ 2 j.ep.le
    apply lt_of_mul_lt_mul_right _ j.dp.le
    rw [j.sq,one_pow,one_mul]
    exact P.outer
  have hn : F.B ≤ n := by
    rw [← p.b,chi_first P.bc P.cd,div_le_iff₀ (sub_pos.mpr (P.bc.trans P.cd))]
    apply le_of_mul_le_mul_right _ P.md
    rw [mul_right_comm n,j.mx]
    have hh := mul_nonneg (sub_pos.mpr P.cd).le P.disk
    unfold mixed Pair.val quad
    linarith only [hh]
  have hu : n ≤ g := by
    apply le_of_sq_le_sq _ j.ep.le
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos j.dp)
    rw [← mul_pow,j.mx,pow_two (P.M.val P.d),← mul_assoc,j.sq]
    unfold Pair.val quad mixed
    linarith only [mul_nonneg (sq_nonneg (P.d-P.c)) (sub_nonneg.mpr
      (P.M.bound (P.cp.trans P.late).le))]
  have hv : g < chi P.c P.d P.y := by
    rw [chi,lt_div_iff₀ (sub_pos.mpr P.dy)]
    apply lt_of_pow_lt_pow_left₀ 2 (sub_pos.mpr P.cy).le
    apply lt_of_mul_lt_mul_right _ P.md.le
    rw [mul_pow,mul_right_comm,j.sq,mul_comm]
    exact P.bound
  have hw := mul_lt_mul_of_pos_left hv F.sp
  rw [p.y] at hw
  exact ⟨⟨m,e,n,g,h.ep,ht,ha,hb,hc,hd,hn,hu,hw⟩,p,h,j⟩

end Model
end
end SPR.N9.Roof

