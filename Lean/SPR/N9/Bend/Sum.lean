import SPR.N9.Bend.Price

/-!
# A common support of five coefficients in the value, slope and price inequalities
-/

namespace SPR.N9.Bend

noncomputable section


/-- The mass of each column is its physical value at the second contact. -/
structure Tickets (P : Shape) (q : ℝ) (e f : Fin 5 → ℝ) : Prop where
  qp : 0 < q
  en : ∀ i, 0 ≤ e i
  fn : ∀ i, 0 ≤ f i
  mass : (∑ i, e i) + ∑ i, f i = q
  slope : (∑ i, e i * P.e₁ i) + ∑ i, f i * P.f₁ i = q * P.a₁
  back : (∑ i, e i * P.E i P.y) + ∑ i, f i * P.F i P.y = q * P.A P.y
  front : (∑ i, e i * P.E i (-P.x)) ≤ q * P.A (-P.x)

variable {P : Shape} {q : ℝ} {e f : Fin 5 → ℝ}

theorem Tickets.paid (h : Tickets P q e f) : (∑ i, e i * P.price i) ≤ q := by
  apply le_of_mul_le_mul_right _ P.right_A
  rw [Finset.sum_mul]
  refine le_trans ?_ h.front
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.paid i (by omega)) (h.en i)

private theorem collect {a b c d : ℝ} {u v : Fin 5 → ℝ} :
    (∑ i, u i * (a * (1 + (v i - b) * c + d * P.price i))) =
    a * ((∑ i, u i) * (1 - b * c) + (∑ i, u i * v i) * c + d * (∑ i, u i * P.price i)) := by
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem Tickets.impossible (h : Tickets P q e f) : False := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (P.back_E (i : Fin 5) (by omega)) (h.en i)
  have hf := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (P.back_F (i : Fin 5) (by omega)) (h.fn i)
  have hh := add_le_add he hf
  have he' := collect (P := P) (a := P.W P.y) (u := e) (v := fun i => P.e₁ i)
    (b := P.w₁) (c := P.y) (d := P.y ^ 2)
  have hf' := collect (P := P) (a := P.W P.y) (u := f) (v := fun i => P.f₁ i)
    (b := P.w₁) (c := P.y) (d := 0)
  simp only [zero_mul,add_zero] at hf'
  simp only [mul_comm (P.y ^ 2)] at he'
  rw [h.back,he',hf'] at hh
  have hu := mul_lt_mul_of_pos_left P.back_A h.qp
  have hn := mul_le_mul_of_nonneg_left h.paid (mul_pos P.Wp (pow_pos P.yp 2)).le
  have hs := congrArg (fun t => t * P.W P.y * P.y) h.slope
  have hm := congrArg (fun t => t * P.W P.y * (1 - P.w₁ * P.y)) h.mass
  linarith only [hh,hu,hn,hs,hm]

end
end SPR.N9.Bend

