module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Cauchy's integral formula on a rectangle

Mathlib's Cauchy-Goursat theorem for a rectangle
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`) says that the integral of a
holomorphic function over the boundary of a rectangle `Complex.Rectangle z w` is `0`. This file
computes the boundary integrals of `(s - a)⁻¹` and `(s - a)⁻²` for a point `a` inside the
rectangle, and deduces Cauchy's integral formula on a rectangle for `H(s)/(s - a)` and
`H(s)/(s - a)²`, which is the residue theorem for the simple and double poles that a contour shift
meets. Mathlib has these results on circles (`circleIntegral.integral_sub_inv_of_mem_ball`,
`circleIntegral.integral_sub_zpow_of_ne`, `DifferentiableOn.circleIntegral_sub_inv_smul`,
`Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable`), and not on
rectangles.

## Main statements

* `Complex.rectangleIntegral`: the integral over the boundary of the rectangle with opposite
  corners `z` and `w`, in the orientation of Mathlib's Cauchy-Goursat theorem.
* `Complex.rectangleIntegral_sub_inv`: the boundary integral of `(s - a)⁻¹` is `2πi`.
* `Complex.rectangleIntegral_sub_inv_sq`: the boundary integral of `((s - a)²)⁻¹` is `0`.
* `Complex.rectangleIntegral_div_sub`, `Complex.rectangleIntegral_div_sub_sq`: Cauchy's formula,
  `∮ H(s)/(s - a) ds = 2πi H(a)` and `∮ H(s)/(s - a)² ds = 2πi H'(a)` for `H` holomorphic on the
  closed rectangle.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral Filter Topology

open scoped Interval Real

namespace Complex

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The integral of `f` over the boundary of the rectangle with opposite corners `z` and `w`:
the bottom side from left to right, minus the top side, plus `i` times the right side upwards,
minus `i` times the left side. This is the expression of
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, which Mathlib also writes as
`wedgeIntegral z w f + wedgeIntegral w z f` (`Complex.wedgeIntegral_add_wedgeIntegral_eq`); it is
counterclockwise when `z.re < w.re` and `z.im < w.im`. -/
noncomputable def rectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

/-- The boundary of the rectangle `Complex.Rectangle z w` with opposite corners `z` and `w`. -/
def rectangleBorder (z w : ℂ) : Set ℂ :=
  {s | s ∈ Rectangle z w ∧ (s.re = z.re ∨ s.re = w.re ∨ s.im = z.im ∨ s.im = w.im)}

private theorem mem_uIcc_of_eq_or_eq {a b c : ℝ} (h : c = a ∨ c = b) : c ∈ [[a, b]] :=
  h.elim (· ▸ left_mem_uIcc) (· ▸ right_mem_uIcc)

private theorem mem_rectangleBorder_bottom {z w : ℂ} {x : ℝ} {c : ℝ} (hx : x ∈ [[z.re, w.re]])
    (hc : c = z.im ∨ c = w.im) : (x + c * I : ℂ) ∈ rectangleBorder z w :=
  ⟨by simp [Rectangle, mem_reProdIm, hx, mem_uIcc_of_eq_or_eq hc], by simp [hc]⟩

private theorem mem_rectangleBorder_side {z w : ℂ} {y : ℝ} {c : ℝ} (hy : y ∈ [[z.im, w.im]])
    (hc : c = z.re ∨ c = w.re) : (c + y * I : ℂ) ∈ rectangleBorder z w :=
  ⟨by simp [Rectangle, mem_reProdIm, hy, mem_uIcc_of_eq_or_eq hc],
    by rcases hc with h | h <;> simp [h]⟩

/-- The four sides of the rectangle are integrable (`IntervalIntegrable` on each side). -/
structure RectangleIntegrable (f : ℂ → E) (z w : ℂ) : Prop where
  bottom : IntervalIntegrable (fun x : ℝ ↦ f (x + z.im * I)) volume z.re w.re
  top : IntervalIntegrable (fun x : ℝ ↦ f (x + w.im * I)) volume z.re w.re
  right : IntervalIntegrable (fun y : ℝ ↦ f (w.re + y * I)) volume z.im w.im
  left : IntervalIntegrable (fun y : ℝ ↦ f (z.re + y * I)) volume z.im w.im

variable {f g : ℂ → E} {z w : ℂ}

omit [NormedSpace ℂ E] in
/-- From `ContinuousOn.intervalIntegrable` on each side. -/
theorem RectangleIntegrable.of_continuousOn (hf : ContinuousOn f (rectangleBorder z w)) :
    RectangleIntegrable f z w := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
    refine hf.comp (by fun_prop) fun x hx ↦ ?_
  · exact mem_rectangleBorder_bottom hx (Or.inl rfl)
  · exact mem_rectangleBorder_bottom hx (Or.inr rfl)
  · exact mem_rectangleBorder_side hx (Or.inr rfl)
  · exact mem_rectangleBorder_side hx (Or.inl rfl)

omit [NormedSpace ℂ E] in
/-- From `IntervalIntegrable.add` on each side. -/
theorem RectangleIntegrable.add (hf : RectangleIntegrable f z w)
    (hg : RectangleIntegrable g z w) : RectangleIntegrable (f + g) z w :=
  ⟨hf.bottom.add hg.bottom, hf.top.add hg.top, hf.right.add hg.right, hf.left.add hg.left⟩

omit [NormedSpace ℂ E] in
/-- From `IntervalIntegrable.sub` on each side. -/
theorem RectangleIntegrable.sub (hf : RectangleIntegrable f z w)
    (hg : RectangleIntegrable g z w) : RectangleIntegrable (f - g) z w :=
  ⟨hf.bottom.sub hg.bottom, hf.top.sub hg.top, hf.right.sub hg.right, hf.left.sub hg.left⟩

/-- From `IntervalIntegrable.smul` on each side. -/
theorem RectangleIntegrable.const_smul (hf : RectangleIntegrable f z w) (c : ℂ) :
    RectangleIntegrable (c • f) z w :=
  ⟨hf.bottom.smul c, hf.top.smul c, hf.right.smul c, hf.left.smul c⟩

/-- From `intervalIntegral.integral_add` on each side. -/
theorem rectangleIntegral_add (hf : RectangleIntegrable f z w) (hg : RectangleIntegrable g z w) :
    rectangleIntegral (f + g) z w = rectangleIntegral f z w + rectangleIntegral g z w := by
  simp only [rectangleIntegral, Pi.add_apply]
  rw [integral_add hf.bottom hg.bottom, integral_add hf.top hg.top,
    integral_add hf.right hg.right, integral_add hf.left hg.left]
  simp only [smul_add]
  abel

/-- From `intervalIntegral.integral_sub` on each side. -/
theorem rectangleIntegral_sub (hf : RectangleIntegrable f z w) (hg : RectangleIntegrable g z w) :
    rectangleIntegral (f - g) z w = rectangleIntegral f z w - rectangleIntegral g z w := by
  simp only [rectangleIntegral, Pi.sub_apply]
  rw [integral_sub hf.bottom hg.bottom, integral_sub hf.top hg.top,
    integral_sub hf.right hg.right, integral_sub hf.left hg.left]
  simp only [smul_sub]
  abel

/-- From `intervalIntegral.integral_smul` on each side. -/
theorem rectangleIntegral_const_smul (c : ℂ) :
    rectangleIntegral (c • f) z w = c • rectangleIntegral f z w := by
  simp only [rectangleIntegral, Pi.smul_apply, intervalIntegral.integral_smul, smul_sub,
    smul_add, smul_comm c I]

/-- From `intervalIntegral.integral_congr` on each side. -/
theorem rectangleIntegral_congr (h : EqOn f g (rectangleBorder z w)) :
    rectangleIntegral f z w = rectangleIntegral g z w := by
  have hx (c : ℝ) (hc : c = z.im ∨ c = w.im) :
      ∫ x : ℝ in z.re..w.re, f (x + c * I) = ∫ x : ℝ in z.re..w.re, g (x + c * I) :=
    integral_congr fun x hx ↦ h (mem_rectangleBorder_bottom hx hc)
  have hy (c : ℝ) (hc : c = z.re ∨ c = w.re) :
      ∫ y : ℝ in z.im..w.im, f (c + y * I) = ∫ y : ℝ in z.im..w.im, g (c + y * I) :=
    integral_congr fun y hy ↦ h (mem_rectangleBorder_side hy hc)
  unfold rectangleIntegral
  rw [hx _ (Or.inl rfl), hx _ (Or.inr rfl), hy _ (Or.inl rfl), hy _ (Or.inr rfl)]

/-- **Cauchy-Goursat theorem** in terms of `rectangleIntegral`: Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
theorem rectangleIntegral_eq_zero_of_differentiableOn (H : DifferentiableOn ℂ f (Rectangle z w)) :
    rectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w H

/-- Mathlib's `HasDerivAt.comp_ofReal` is the case `E = ℂ`. -/
private theorem hasDerivAt_comp_ofReal {G : ℂ → E} {e : E} {x : ℝ} (h : HasDerivAt G e x) :
    HasDerivAt (fun y : ℝ ↦ G y) e x := by
  simpa [Function.comp_def] using h.scomp x ofRealCLM.hasDerivAt

variable [CompleteSpace E]

/-- The boundary integral of a derivative is `0`: if `G' = f` at every point of the boundary and
`f` is continuous there, then `∮ f = 0`, by `intervalIntegral.integral_eq_sub_of_hasDerivAt` on
each side. Mathlib's `DifferentiableOn.isConservativeOn` needs `f` holomorphic on the closed
rectangle. -/
theorem rectangleIntegral_eq_zero_of_hasDerivAt {G : ℂ → E}
    (hG : ∀ s ∈ rectangleBorder z w, HasDerivAt G (f s) s)
    (hf : ContinuousOn f (rectangleBorder z w)) : rectangleIntegral f z w = 0 := by
  have hi := RectangleIntegrable.of_continuousOn hf
  have hx (c : ℝ) (hc : c = z.im ∨ c = w.im) :
      ∫ x : ℝ in z.re..w.re, f (x + c * I) = G (w.re + c * I) - G (z.re + c * I) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ G (x + c * I)) (fun x hx ↦ ?_) ?_
    · exact hasDerivAt_comp_ofReal
        ((hG _ (mem_rectangleBorder_bottom hx hc)).comp_add_const (x : ℂ) (c * I))
    · rcases hc with rfl | rfl
      · exact hi.bottom
      · exact hi.top
  have hy (c : ℝ) (hc : c = z.re ∨ c = w.re) :
      I • ∫ y : ℝ in z.im..w.im, f (c + y * I) = G (c + w.im * I) - G (c + z.im * I) := by
    rw [← intervalIntegral.integral_smul]
    refine integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ G (c + y * I)) (fun y hy ↦ ?_) ?_
    · have h1 : HasDerivAt (fun y : ℂ ↦ (c : ℂ) + y * I) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (c : ℂ)
      exact hasDerivAt_comp_ofReal ((hG _ (mem_rectangleBorder_side hy hc)).scomp (y : ℂ) h1)
    · rcases hc with rfl | rfl
      · exact hi.left.smul I
      · exact hi.right.smul I
  unfold rectangleIntegral
  rw [hx _ (Or.inl rfl), hx _ (Or.inr rfl), hy _ (Or.inr rfl), hy _ (Or.inl rfl)]
  abel

end Defs

section Poles

variable {z w a : ℂ}

/-- A point of the open rectangle `(z.re, w.re) × (z.im, w.im)` is in the interior of
`Rectangle z w` (`Complex.interior_reProdIm`). -/
private theorem rectangle_mem_nhds (ha1 : z.re < a.re) (ha2 : a.re < w.re) (ha3 : z.im < a.im)
    (ha4 : a.im < w.im) : Rectangle z w ∈ 𝓝 a := by
  rw [← mem_interior_iff_mem_nhds, Rectangle, interior_reProdIm, uIcc_of_lt (ha1.trans ha2),
    uIcc_of_lt (ha3.trans ha4), interior_Icc, interior_Icc]
  exact ⟨⟨ha1, ha2⟩, ha3, ha4⟩

private theorem ne_of_mem_rectangleBorder (ha1 : z.re < a.re) (ha2 : a.re < w.re)
    (ha3 : z.im < a.im) (ha4 : a.im < w.im) {s : ℂ} (hs : s ∈ rectangleBorder z w) : s ≠ a := by
  rintro rfl
  rcases hs.2 with h | h | h | h <;> linarith

/-- An integral of the logarithmic derivative along a segment on which the logarithm is
holomorphic, by `intervalIntegral.integral_eq_sub_of_hasDerivAt` and `HasDerivAt.clog_real`
(Mathlib's `integral_inv` is the real case). -/
private theorem integral_div_of_mem_slitPlane {g : ℝ → ℂ} {g' : ℂ} {u v : ℝ}
    (hg : ∀ x, HasDerivAt g g' x) (hs : ∀ x ∈ [[u, v]], g x ∈ slitPlane) :
    ∫ x in u..v, g' / g x = log (g v) - log (g u) := by
  refine integral_eq_sub_of_hasDerivAt (fun x hx ↦ (hg x).clog_real (hs x hx)) ?_
  refine ContinuousOn.intervalIntegrable ?_
  have hc : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt
  exact continuousOn_const.div hc.continuousOn fun x hx ↦ slitPlane_ne_zero (hs x hx)

/-- **The boundary integral of `(s - a)⁻¹`** around a point `a` inside the rectangle is `2πi`.
Mathlib has the circle version, `circleIntegral.integral_sub_inv_of_mem_ball`. -/
theorem rectangleIntegral_sub_inv (ha1 : z.re < a.re) (ha2 : a.re < w.re) (ha3 : z.im < a.im)
    (ha4 : a.im < w.im) : rectangleIntegral (fun s ↦ (s - a)⁻¹) z w = 2 * π * I := by
  have hx (c : ℝ) (hc : c ≠ a.im) :
      ∫ x : ℝ in z.re..w.re, (x + c * I - a)⁻¹ =
        log (w.re + c * I - a) - log (z.re + c * I - a) := by
    have h := integral_div_of_mem_slitPlane (g := fun x : ℝ ↦ (x : ℂ) + c * I - a) (g' := 1)
      (u := z.re) (v := w.re) (fun x ↦ by simpa using ((hasDerivAt_id (x : ℂ)).add_const
        (c * I - a)).comp_ofReal) (fun x _ ↦ by
          rw [mem_slitPlane_iff]; right; simp [sub_eq_zero, hc])
    simpa [one_div] using h
  have hy (c : ℝ) (hc : a.re < c) :
      I • ∫ y : ℝ in z.im..w.im, (c + y * I - a)⁻¹ =
        log (c + w.im * I - a) - log (c + z.im * I - a) := by
    have h := integral_div_of_mem_slitPlane (g := fun y : ℝ ↦ (c : ℂ) + y * I - a) (g' := I)
      (u := z.im) (v := w.im) (fun y ↦ by
        simpa using (((hasDerivAt_id (y : ℂ)).mul_const I).const_add (c : ℂ)).sub_const
          a |>.comp_ofReal) (fun y _ ↦ by rw [mem_slitPlane_iff]; left; simp [hc])
    rw [← h, ← intervalIntegral.integral_smul]
    simp [div_eq_mul_inv]
  have hl :
      I • ∫ y : ℝ in z.im..w.im, (z.re + y * I - a)⁻¹ =
        log (-(z.re + w.im * I - a)) - log (-(z.re + z.im * I - a)) := by
    have h := integral_div_of_mem_slitPlane (g := fun y : ℝ ↦ -((z.re : ℂ) + y * I - a))
      (g' := -I) (u := z.im) (v := w.im) (fun y ↦ by
        simpa using ((((hasDerivAt_id (y : ℂ)).mul_const I).const_add (z.re : ℂ)).sub_const
          a).neg.comp_ofReal) (fun y _ ↦ by rw [mem_slitPlane_iff]; left; simp [ha1])
    rw [← h, ← intervalIntegral.integral_smul]
    refine integral_congr fun y _ ↦ ?_
    simp only [smul_eq_mul, div_eq_mul_inv, inv_neg, mul_neg, neg_mul, neg_neg]
  have hp : log (z.re + w.im * I - a) - log (-(z.re + w.im * I - a)) = π * I := by
    have him : 0 < (z.re + w.im * I - a : ℂ).im := by simp [ha4]
    generalize (z.re + w.im * I - a : ℂ) = p at him ⊢
    apply Complex.ext
    · simp [log_re, norm_neg]
    · simp [log_im, arg_neg_eq_arg_sub_pi_of_im_pos him]
  have hq : log (-(z.re + z.im * I - a)) - log (z.re + z.im * I - a) = π * I := by
    have him : (z.re + z.im * I - a : ℂ).im < 0 := by simp [ha3]
    generalize (z.re + z.im * I - a : ℂ) = q at him ⊢
    apply Complex.ext
    · simp [log_re, norm_neg]
    · simp [log_im, arg_neg_eq_arg_add_pi_of_im_neg him]
  unfold rectangleIntegral
  rw [hx _ ha3.ne, hx _ ha4.ne', hy _ ha2, hl]
  linear_combination hp + hq

/-- **The boundary integral of `(s - a)⁻²`** around a point `a` inside the rectangle is `0`:
`-(s - a)⁻¹` is a primitive on the boundary. Mathlib has the circle version,
`circleIntegral.integral_sub_zpow_of_ne`. -/
theorem rectangleIntegral_sub_inv_sq (ha1 : z.re < a.re) (ha2 : a.re < w.re) (ha3 : z.im < a.im)
    (ha4 : a.im < w.im) : rectangleIntegral (fun s ↦ ((s - a) ^ 2)⁻¹) z w = 0 := by
  refine rectangleIntegral_eq_zero_of_hasDerivAt (G := fun s ↦ -(s - a)⁻¹) (fun s hs ↦ ?_) ?_
  · have hs' := sub_ne_zero.2 (ne_of_mem_rectangleBorder ha1 ha2 ha3 ha4 hs)
    have h := (((hasDerivAt_id s).sub_const a).inv hs').neg
    convert h using 1
    · ext x
      simp
    · simp only [id]
      ring
  · refine continuousOn_of_forall_continuousAt fun s hs ↦ ?_
    have hs' := sub_ne_zero.2 (ne_of_mem_rectangleBorder ha1 ha2 ha3 ha4 hs)
    exact ((continuous_id.sub continuous_const).pow 2).continuousAt.inv₀ (pow_ne_zero 2 hs')

/-- **Cauchy's integral formula on a rectangle**: for `H` holomorphic on the closed rectangle and
`a` inside it, `∮ H(s)/(s - a) ds = 2πi H(a)`. Mathlib has the circle version,
`DifferentiableOn.circleIntegral_sub_inv_smul`. -/
theorem rectangleIntegral_div_sub {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (Rectangle z w))
    (ha1 : z.re < a.re)
    (ha2 : a.re < w.re) (ha3 : z.im < a.im) (ha4 : a.im < w.im) :
    rectangleIntegral (fun s ↦ H s / (s - a)) z w = 2 * π * I * H a := by
  have hR := rectangle_mem_nhds ha1 ha2 ha3 ha4
  have hd : DifferentiableOn ℂ (dslope H a) (Rectangle z w) :=
    (differentiableOn_dslope hR).2 hH
  have hborder : rectangleBorder z w ⊆ Rectangle z w := fun s hs ↦ hs.1
  have hinv : ContinuousOn (fun s ↦ (s - a)⁻¹) (rectangleBorder z w) :=
    continuousOn_of_forall_continuousAt fun s hs ↦
      (continuous_id.sub continuous_const).continuousAt.inv₀
        (sub_ne_zero.2 (ne_of_mem_rectangleBorder ha1 ha2 ha3 ha4 hs))
  have h1 : RectangleIntegrable (H a • fun s ↦ (s - a)⁻¹) z w :=
    (RectangleIntegrable.of_continuousOn hinv).const_smul _
  have h2 : RectangleIntegrable (dslope H a) z w :=
    RectangleIntegrable.of_continuousOn (hd.continuousOn.mono hborder)
  rw [rectangleIntegral_congr (g := (H a • fun s ↦ (s - a)⁻¹) + dslope H a) (fun s hs ↦ ?_),
    rectangleIntegral_add h1 h2, rectangleIntegral_const_smul, rectangleIntegral_sub_inv ha1 ha2
    ha3 ha4, rectangleIntegral_eq_zero_of_differentiableOn hd]
  · simp only [smul_eq_mul, add_zero]
    ring
  · have hs' := ne_of_mem_rectangleBorder ha1 ha2 ha3 ha4 hs
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dslope_of_ne _ hs', slope_def_field]
    field_simp [sub_ne_zero.2 hs']
    ring

/-- **Cauchy's integral formula on a rectangle for the derivative**: for `H` holomorphic on the
closed rectangle and `a` inside it, `∮ H(s)/(s - a)² ds = 2πi H'(a)`. Mathlib has the circle
version, `Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable`. -/
theorem rectangleIntegral_div_sub_sq {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (Rectangle z w))
    (ha1 : z.re < a.re)
    (ha2 : a.re < w.re) (ha3 : z.im < a.im) (ha4 : a.im < w.im) :
    rectangleIntegral (fun s ↦ H s / (s - a) ^ 2) z w = 2 * π * I * deriv H a := by
  have hR := rectangle_mem_nhds ha1 ha2 ha3 ha4
  have hd : DifferentiableOn ℂ (dslope H a) (Rectangle z w) :=
    (differentiableOn_dslope hR).2 hH
  have hdd : DifferentiableOn ℂ (dslope (dslope H a) a) (Rectangle z w) :=
    (differentiableOn_dslope hR).2 hd
  have hborder : rectangleBorder z w ⊆ Rectangle z w := fun s hs ↦ hs.1
  have hne {s : ℂ} (hs : s ∈ rectangleBorder z w) : s - a ≠ 0 :=
    sub_ne_zero.2 (ne_of_mem_rectangleBorder ha1 ha2 ha3 ha4 hs)
  have hinv : ContinuousOn (fun s ↦ (s - a)⁻¹) (rectangleBorder z w) :=
    continuousOn_of_forall_continuousAt fun s hs ↦
      (continuous_id.sub continuous_const).continuousAt.inv₀ (hne hs)
  have hinv2 : ContinuousOn (fun s ↦ ((s - a) ^ 2)⁻¹) (rectangleBorder z w) :=
    continuousOn_of_forall_continuousAt fun s hs ↦
      ((continuous_id.sub continuous_const).pow 2).continuousAt.inv₀ (pow_ne_zero 2 (hne hs))
  have h1 : RectangleIntegrable (H a • fun s ↦ ((s - a) ^ 2)⁻¹) z w :=
    (RectangleIntegrable.of_continuousOn hinv2).const_smul _
  have h2 : RectangleIntegrable (deriv H a • fun s ↦ (s - a)⁻¹) z w :=
    (RectangleIntegrable.of_continuousOn hinv).const_smul _
  have h3 : RectangleIntegrable (dslope (dslope H a) a) z w :=
    RectangleIntegrable.of_continuousOn (hdd.continuousOn.mono hborder)
  rw [rectangleIntegral_congr (g := (H a • fun s ↦ ((s - a) ^ 2)⁻¹) +
      (deriv H a • fun s ↦ (s - a)⁻¹) + dslope (dslope H a) a) (fun s hs ↦ ?_),
    rectangleIntegral_add (h1.add h2) h3, rectangleIntegral_add h1 h2,
    rectangleIntegral_const_smul, rectangleIntegral_const_smul,
    rectangleIntegral_sub_inv_sq ha1 ha2 ha3 ha4, rectangleIntegral_sub_inv ha1 ha2 ha3 ha4,
    rectangleIntegral_eq_zero_of_differentiableOn hdd]
  · simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
    ring
  · have hs' := ne_of_mem_rectangleBorder ha1 ha2 ha3 ha4 hs
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dslope_of_ne _ hs', slope_def_field,
      dslope_same]
    field_simp [hne hs]
    ring

end Poles

end Complex
