import SPR.N9.FourValues.Positive

/-!
# Reading the true quotient at a pin

Each observed value is F/H before any scale change. The equality with
the weak quotient is used only to prove the orientation.
-/
namespace SPR.N9.FourValues
noncomputable section
open Shift Polynomial SPR.General.RadiusBound SixValues

variable {D : Data} {r : ℕ} {p : Bool}

/-- True quotient, with no weak roots or fitted parameter. -/
def truePoint (a : Pin D r p) : Point :=
  ⟨a.t,(D.A true (choice true r)).eval a.t / (D.A false (choice false r)).eval a.t⟩

def Xval (D : Data) (t : ℝ) := (D.P true).eval t
def live (D : Data) (a : Point) : Prop :=
  Xval D a.t * a.y = -(D.P false).eval a.t

theorem live_pin (h : D.Valid) (a : Pin D r p) : live D (truePoint a) := by
  have hz := a.balance_row _ _ rfl rfl
  rw [eval_mul,eval_mul] at hz
  simp only [live,truePoint,Xval,← mul_div_assoc]
  rw [div_eq_iff (a.ne h false _ rfl)]
  linarith only [hz]

theorem factor_X (h : D.Valid) (t : ℝ) :
    Xval D t = (D.P true).coeff 4 * (nodeProduct (roots D)).eval t := by
  rw [Xval,h.hi_eval,eval_nodeProduct,Fin.prod_univ_four]
  rfl

theorem divided (h : D.Valid) {a b : Point} (ha : live D a) (hb : live D b)
    (hab : a.t < b.t) :
    Xval D a.t * a.slope b * Xval D b.t =
      (D.P true).coeff 4 * kernel (roots D) (D.P false) a.t b.t := by
  have hd := bezout (roots D) (D.P false) h.hi_order.injective
    (lt_of_le_of_lt h.lo (by decide : 3 < 4)) a.t b.t
  unfold live at ha hb
  rw [Point.slope,← mul_div_assoc,div_mul_eq_mul_div,div_eq_iff (sub_pos.mpr hab).ne']
  calc
    _ = (D.P false).eval a.t * Xval D b.t - (D.P false).eval b.t * Xval D a.t := by
      linear_combination Xval D a.t * hb - Xval D b.t * ha
    _ = _ := by
      rw [factor_X h,factor_X h]
      linear_combination (D.P true).coeff 4 * hd

/-- The determinant uses only actual signed endpoint evaluations. -/
def area (u v : Fin 4 → Point) :=
  (Matrix.of fun i j => (u i).slope (v j)).det

def scale (D : Data) (u : Fin 4 → Point) :=
  ∏ i, Xval D (u i).t

theorem orientation (h : D.Valid) (hp : 0 < (D.P false).coeff 3)
    {u v : Fin 4 → Point} (hu : ∀ i, live D (u i)) (hv : ∀ i, live D (v i))
    (tu : StrictMono fun i => (u i).t) (tv : StrictMono fun i => (v i).t)
    (huv : ∀ i j, (u i).t < (v j).t) :
    0 < scale D u * area u v * scale D v := by
  let G : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => (u i).slope (v j)
  let K : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j => kernel (roots D) (D.P false) (u i).t (v j).t
  have hk : 0 < K.det :=
    det_kernel _ _ h.hi_order.injective (weights h hp) tu tv
  have he : Matrix.diagonal (fun i => Xval D (u i).t) * G *
      Matrix.diagonal (fun i => Xval D (v i).t) = (D.P true).coeff 4 • K := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
    exact divided h (hu i) (hv j) (huv i j)
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
    Matrix.det_smul] at hd
  change 0 < (∏ i, Xval D (u i).t) * G.det * (∏ i, Xval D (v i).t)
  rw [hd]
  exact mul_pos (pow_pos h.lead _) hk

end
end SPR.N9.FourValues
