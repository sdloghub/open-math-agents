import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic

/-!
# Zero-window criterion for the Oppermann intervals

The high-frequency Mellin bound is proved here. The short-interval explicit
formula with the remaining density and proper-power estimates is represented
by a limiting remainder in the transfer theorem. A pointwise upper bound for
the retained zeros is a separate hypothesis.
-/

namespace A008621ZeroWindow

open Filter Finset
open scoped Topology

/-- The two shifted square roots use one grid with spacing one half. -/
noncomputable def gridPoint (n : ℕ) (right : Bool) : ℝ :=
  if right then n + 1 / 4 else n - 1 / 4

theorem grid_spacing (n : ℕ) :
    gridPoint n true - gridPoint n false = 1 / 2 ∧
    gridPoint (n + 1) false - gridPoint n true = 1 / 2 := by
  simp only [gridPoint, Bool.false_eq_true, if_false, if_true, Nat.cast_add, Nat.cast_one]
  constructor <;> ring

theorem left_endpoints (n : ℕ) (hn : 1 ≤ n) :
    let u := gridPoint n false
    (((n * (n - 1) : ℕ) : ℝ) = u ^ 2 - u / 2 - 3 / 16) ∧
    (((n ^ 2 : ℕ) : ℝ) = u ^ 2 + u / 2 + 1 / 16) := by
  simp only [gridPoint, Bool.false_eq_true, if_false, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hn, Nat.cast_one]
  constructor <;> ring

theorem right_endpoints (n : ℕ) :
    let u := gridPoint n true
    (((n ^ 2 : ℕ) : ℝ) = u ^ 2 - u / 2 + 1 / 16) ∧
    (((n * (n + 1) : ℕ) : ℝ) = u ^ 2 + u / 2 - 3 / 16) := by
  simp only [gridPoint, if_true, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  constructor <;> ring

/-- A linear window of radius `u / 4` lies inside the corresponding strict
Oppermann interval. -/
theorem compact_grid_support {n t : ℕ} (hn : 2 ≤ n) (right : Bool)
    (ht : |(t : ℝ) - (gridPoint n right) ^ 2| ≤ gridPoint n right / 4) :
    t ∈ if right then Ioo (n ^ 2) (n * (n + 1)) else Ioo (n * (n - 1)) (n ^ 2) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  cases right with
  | false =>
    simp only [Bool.false_eq_true, if_false, Finset.mem_Ioo]
    have h := left_endpoints n hn1
    obtain ⟨ha, hb⟩ := abs_le.mp ht
    have hu : 0 < gridPoint n false := by unfold gridPoint; simp; linarith
    constructor
    · exact_mod_cast (show (((n * (n - 1)) : ℕ) : ℝ) < t by rw [h.1]; linarith)
    · exact_mod_cast (show (t : ℝ) < ((n ^ 2 : ℕ) : ℝ) by rw [h.2]; linarith)
  | true =>
    simp only [if_true, Finset.mem_Ioo]
    have h := right_endpoints n
    obtain ⟨ha, hb⟩ := abs_le.mp ht
    have hu : (2 : ℝ) ≤ gridPoint n true := by unfold gridPoint; simp; linarith
    constructor
    · exact_mod_cast (show ((n ^ 2 : ℕ) : ℝ) < t by rw [h.1]; linarith)
    · exact_mod_cast (show (t : ℝ) < (((n * (n + 1)) : ℕ) : ℝ) by rw [h.2]; linarith)

/-- Compare the exact logarithmic half-width with the relative linear widths
at the two endpoints. -/
theorem log_halfWidth_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / (2 * b) ≤ Real.log (b / a) / 2 ∧
      Real.log (b / a) / 2 ≤ (b - a) / (2 * a) := by
  have hb := ha.trans_le hab
  have hlo := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  have hhi := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hl : (b - a) / (2 * b) = (1 - (b / a)⁻¹) / 2 := by
    rw [inv_div]
    field_simp
  have hr : (b - a) / (2 * a) = (b / a - 1) / 2 := by
    field_simp
  rw [hl, hr]
  exact ⟨by linarith, by linarith⟩

/-- The normalized Laplace transform of the uniform density on the box. -/
noncomputable def boxTransform (r : ℝ) (s : ℂ) : ℂ :=
  let z := s * (r : ℂ)
  if z = 0 then 1 else Complex.sinh z / z

/-- The box factor is the normalized integral of a complex exponential. -/
theorem boxTransform_eq_integral {r : ℝ} (hr : 0 < r) (s : ℂ) :
    boxTransform r s =
      (∫ v : ℝ in (-r)..r, Complex.exp (s * (v : ℂ))) / (2 * (r : ℂ)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  by_cases hs : s = 0
  · subst s
    simp only [boxTransform, zero_mul, eq_self, if_true, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, add_smul, Complex.real_smul,
      mul_one]
    rw [← two_mul, div_self (mul_ne_zero (by norm_num) hrC)]
  · have hsr : s * (r : ℂ) ≠ 0 := mul_ne_zero hs hrC
    unfold boxTransform
    rw [if_neg hsr, integral_exp_mul_complex hs, Complex.sinh, Complex.ofReal_neg, mul_neg]
    field_simp

private theorem boxTransform_eq_unit_integral (r : ℝ) (s : ℂ) :
    boxTransform r s =
      (∫ v : ℝ in (-1 : ℝ)..1, Complex.exp (s * (r : ℂ) * (v : ℂ))) / 2 := by
  simpa [boxTransform] using boxTransform_eq_integral zero_lt_one (s * (r : ℂ))

/-- A normalized box transform changes by at most twice the change of its
complex argument, for a displacement of norm at most one from a purely
imaginary argument. -/
theorem boxTransform_close_to_imaginary {r t : ℝ} {s q : ℂ}
    (hq : (q * (t : ℂ)).re = 0)
    (hclose : ‖s * (r : ℂ) - q * (t : ℂ)‖ ≤ 1) :
    ‖boxTransform r s - boxTransform t q‖ ≤ 2 * ‖s * (r : ℂ) - q * (t : ℂ)‖ := by
  let d := s * (r : ℂ) - q * (t : ℂ)
  let f := fun v : ℝ => Complex.exp (s * (r : ℂ) * (v : ℂ))
  let g := fun v : ℝ => Complex.exp (q * (t : ℂ) * (v : ℂ))
  have hf : IntervalIntegrable f MeasureTheory.volume (-1) 1 :=
    (show Continuous f by dsimp [f]; fun_prop).intervalIntegrable _ _
  have hg : IntervalIntegrable g MeasureTheory.volume (-1) 1 :=
    (show Continuous g by dsimp [g]; fun_prop).intervalIntegrable _ _
  have hbound : ‖∫ v : ℝ in (-1 : ℝ)..1, f v - g v‖ ≤ (2 * ‖d‖) * |1 - (-1 : ℝ)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    have hle : (-1 : ℝ) ≤ 1 := by norm_num
    rw [Set.uIoc_of_le hle] at hv
    have hav : |v| ≤ 1 := abs_le.mpr ⟨hv.1.le, hv.2⟩
    have hnorm : ‖d * (v : ℂ)‖ ≤ ‖d‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) hav
    have he : ‖Complex.exp (q * (t : ℂ) * (v : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        hq, zero_mul, mul_zero, sub_zero, Real.exp_zero]
    have hrew : f v - g v =
        (Complex.exp (d * (v : ℂ)) - 1) * Complex.exp (q * (t : ℂ) * (v : ℂ)) := by
      dsimp [f, g, d]
      simp only [sub_mul, Complex.exp_sub, one_mul,
        div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
    rw [hrew, norm_mul, he, mul_one]
    exact (Complex.norm_exp_sub_one_le (hnorm.trans hclose)).trans
      (mul_le_mul_of_nonneg_left hnorm (by norm_num))
  rw [boxTransform_eq_unit_integral, boxTransform_eq_unit_integral]
  change ‖(∫ v in (-1 : ℝ)..1, f v) / 2 - (∫ v in (-1 : ℝ)..1, g v) / 2‖ ≤ _
  rw [← sub_div, ← intervalIntegral.integral_sub hf hg, norm_div]
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  norm_num [d] at hbound ⊢
  exact hbound

/-- Mellin transform for two boxes of radius H/4 and m boxes of radius H/(2*m). -/
noncomputable def boxMellin (x H : ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  Complex.exp ((s - 1) * (Real.log x : ℂ)) *
    boxTransform (H / 4) (s - 1) ^ 2 *
    boxTransform (H / (2 * m)) (s - 1) ^ m

@[simp] theorem boxMellin_one (x H : ℝ) (m : ℕ) : boxMellin x H m 1 = 1 := by
  simp [boxMellin, boxTransform]

private theorem norm_sinh_le {z : ℂ} {r : ℝ} (hr : |z.re| ≤ r) :
    ‖Complex.sinh z‖ ≤ Real.exp r := by
  have hpos : ‖Complex.exp z‖ ≤ Real.exp r := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) hr)
  have hneg : ‖Complex.exp (-z)‖ ≤ Real.exp r := by
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr (le_trans (neg_le_abs _) hr)
  rw [Complex.sinh, norm_div]
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact (norm_sub_le _ _).trans (by linarith)

theorem boxTransform_high {r D : ℝ} {s : ℂ}
    (hr : 0 < r) (hband : |s.re| ≤ 1) (hD : 0 < D) (hHeight : D ≤ |s.im|) :
    ‖boxTransform r s‖ ≤ Real.exp r / (r * D) := by
  let z := s * (r : ℂ)
  have hzRe : z.re = s.re * r := by simp [z, Complex.mul_re]
  have hzIm : z.im = s.im * r := by simp [z, Complex.mul_im]
  have hdenom : r * D ≤ ‖z‖ := by
    calc
      r * D ≤ r * |s.im| := mul_le_mul_of_nonneg_left hHeight hr.le
      _ = |z.im| := by rw [hzIm, abs_mul, abs_of_pos hr, mul_comm]
      _ ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hz : z ≠ 0 := norm_pos_iff.mp ((mul_pos hr hD).trans_le hdenom)
  have hn : ‖Complex.sinh z‖ ≤ Real.exp r := by
    apply norm_sinh_le
    rw [hzRe, abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_right hband hr.le).trans_eq (one_mul r)
  change ‖if z = 0 then 1 else Complex.sinh z / z‖ ≤ _
  rw [if_neg hz, norm_div]
  exact div_le_div_of_nonneg_right hn (norm_nonneg _) |>.trans
    (div_le_div_of_nonneg_left (Real.exp_nonneg _) (mul_pos hr hD) hdenom)

/-- Pointwise decay on the j-th dyadic height band, with the normalization
and the constant used in the explicit formula. -/
theorem boxMellin_high_band {x H T : ℝ} {m j : ℕ} {s : ℂ}
    (hx : 1 ≤ x) (hH : 0 < H) (hT : 0 < T) (hm : 2 ≤ m)
    (hcut : 8 * (m : ℝ) ≤ H * T) (hRe : 0 ≤ s.re ∧ s.re ≤ 1)
    (hIm : T * 2 ^ j ≤ |s.im|) :
    ‖boxMellin x H m s‖ ≤ Real.exp H * (1 / (4 * 2 ^ j)) ^ m := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < m := by linarith
  have hShift : |(s - 1).re| ≤ 1 := by
    rw [Complex.sub_re, Complex.one_re, abs_le]
    constructor <;> linarith [hRe.1, hRe.2]
  have himEq : |(s - 1).im| = |s.im| := by simp
  rw [← himEq] at hIm
  have hLarge : ‖boxTransform (H / 4) (s - 1)‖ ≤ Real.exp (H / 4) := by
    have hgt : 0 < T * (2 : ℝ) ^ j := by positivity
    have hc : (1 : ℝ) ≤ (H / 4) * (T * 2 ^ j) := by
      have hHT : 4 ≤ H * T := by linarith
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hp (mul_nonneg hH.le hT.le)]
    refine (boxTransform_high (by positivity) hShift hgt hIm).trans ?_
    exact div_le_self (Real.exp_nonneg _) hc
  have hSmall : ‖boxTransform (H / (2 * m)) (s - 1)‖ ≤
      Real.exp (H / (2 * m)) * (1 / (4 * 2 ^ j)) := by
    have hpow : 0 < (2 : ℝ) ^ j := by positivity
    have hgt : 0 < T * (2 : ℝ) ^ j := by positivity
    have hmul : 4 * (2 : ℝ) ^ j ≤ (H / (2 * m)) * (T * 2 ^ j) := by
      have hbase : 4 ≤ H / (2 * (m : ℝ)) * T := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbase hpow.le
    refine (boxTransform_high (by positivity) hShift hgt hIm).trans ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hmul
  have hphase : ‖Complex.exp ((s - 1) * (Real.log x : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.sub_re, Complex.one_re]
    conv_rhs => rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [hRe.2])
      (Real.log_nonneg hx))
  rw [boxMellin, norm_mul, norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ Real.exp (H / 4) ^ 2 * (Real.exp (H / (2 * m)) * (1 / (4 * 2 ^ j))) ^ m := by
      refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) hSmall _) (by positivity)
        (by positivity)
      simpa using mul_le_mul hphase (pow_le_pow_left₀ (norm_nonneg _) hLarge _)
        (by positivity) zero_le_one
    _ = Real.exp H * (1 / (4 * 2 ^ j)) ^ m := by
      rw [mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      push_cast
      field_simp
      ring

/-- On the imaginary axis the box factor becomes the real sinc factor. -/
theorem boxTransform_mul_I (r t : ℝ) :
    boxTransform r ((t : ℂ) * Complex.I) = (Real.sinc (t * r) : ℂ) := by
  have hz : (t : ℂ) * Complex.I * (r : ℂ) = ((t * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold boxTransform
  rw [hz]
  by_cases ht : t * r = 0
  · simp [ht]
  · have hne : ((t * r : ℝ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
    rw [if_neg hne, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sinc, if_neg ht,
      Complex.ofReal_div, mul_div_mul_right _ _ Complex.I_ne_zero]

/-- A dyadic counting envelope gives a uniform bound on every finite sum
of full dyadic bands. Indexing by an abstract type permits multiplicities. -/
theorem sum_high_bands_le {ι : Type*} (z : ι → ℂ) (band : ℕ → Finset ι)
    {x H T A : ℝ} {m J : ℕ} (hx : 1 ≤ x) (hH : 0 < H) (hT : 0 < T)
    (hm : 4 ≤ m) (hcut : 8 * (m : ℝ) ≤ H * T) (hA : 0 ≤ A)
    (hCount : ∀ j, ((band j).card : ℝ) ≤ A * 4 ^ j)
    (hStrip : ∀ j i, i ∈ band j → 0 ≤ (z i).re ∧ (z i).re ≤ 1)
    (hHeight : ∀ j i, i ∈ band j → T * 2 ^ j ≤ |(z i).im|) :
    ∑ j ∈ range J, ∑ i ∈ band j, ‖boxMellin x H m (z i)‖ ≤
      2 * A * Real.exp H * (1 / 4) ^ m := by
  let C := A * Real.exp H * (1 / 4) ^ m
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hhalf : (1 / 2 : ℝ) ^ m ≤ 1 / 16 := by
    calc
      (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      _ = 1 / 16 := by norm_num
  have hBand (j : ℕ) :
      ∑ i ∈ band j, ‖boxMellin x H m (z i)‖ ≤ C * (1 / 4) ^ j := by
    have hBase : (1 / (4 * 2 ^ j) : ℝ) ^ m =
        (1 / 4 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ j := by
      have hsplit : (1 / (4 * (2 : ℝ) ^ j)) = (1 / 4) * (1 / 2) ^ j := by
        rw [div_pow, one_pow]
        ring
      rw [hsplit, mul_pow, ← pow_mul, mul_comm j m, pow_mul]
    calc
      _ ≤ ∑ _i ∈ band j, Real.exp H * (1 / (4 * 2 ^ j)) ^ m := by
        apply Finset.sum_le_sum
        intro i hi
        exact boxMellin_high_band hx hH hT (by omega) hcut (hStrip j i hi) (hHeight j i hi)
      _ ≤ (A * 4 ^ j) * (Real.exp H * (1 / (4 * 2 ^ j)) ^ m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hCount j) (by positivity)
      _ ≤ (A * 4 ^ j) * (Real.exp H * ((1 / 4) ^ m * (1 / 16) ^ j)) := by
        rw [hBase]
        gcongr
      _ = C * (1 / 4) ^ j := by
        have hsmall : (4 : ℝ) ^ j * (1 / 16 : ℝ) ^ j = (1 / 4 : ℝ) ^ j := by
          rw [← mul_pow]
          norm_num
        calc
          _ = C * ((4 : ℝ) ^ j * (1 / 16 : ℝ) ^ j) := by dsimp [C]; ring
          _ = _ := by rw [hsmall]
  have hGeom : ∑ j ∈ range J, (1 / 4 : ℝ) ^ j ≤ 2 := by
    induction J with
    | zero => simp
    | succ J ih =>
        rw [Finset.sum_range_succ']
        simp only [pow_succ', ← Finset.mul_sum, pow_zero]
        linarith
  calc
    _ ≤ ∑ j ∈ range J, C * (1 / 4) ^ j := Finset.sum_le_sum (fun j _ => hBand j)
    _ ≤ C * 2 := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hGeom hC
    _ = _ := by dsimp [C]; ring

/-- A logarithmic smoothing order absorbs a quadratic power of u in the
dyadic tail. The actual tail constant also contains the counting envelope. -/
theorem cutoff_factor_le_inv_sq {u : ℝ} (hu : 0 < u) :
    (1 / 4 : ℝ) ^ (2 * ⌈Real.log u⌉₊) ≤ u⁻¹ ^ 2 := by
  have hbase : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) (Real.exp_one_lt_three.le.trans (by norm_num))
  have hCeil := Nat.le_ceil (Real.log u)
  calc
    _ ≤ Real.exp (-1) ^ (2 * ⌈Real.log u⌉₊) :=
      pow_le_pow_left₀ (by norm_num) hbase _
    _ = Real.exp (-(2 * (⌈Real.log u⌉₊ : ℝ))) := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    _ ≤ Real.exp (-(2 * Real.log u)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = u⁻¹ ^ 2 := by
      rw [show -(2 * Real.log u) = (↑(2 : ℕ) : ℝ) * (-Real.log u) by simp,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log hu]

/-- The choice T = 20 m u lies above the required cutoff whenever H u ≥ 2/5.
Combined with the logarithmic smoothing order, the bound is O(A/u²) for bounded H. -/
theorem sum_high_bands_at_grid_scale {ι : Type*} (z : ι → ℂ) (band : ℕ → Finset ι)
    {u x H A : ℝ} {J : ℕ} (hu : 0 < u) (hx : 1 ≤ x) (hH : 0 < H)
    (hWidth : 2 / 5 ≤ H * u) (hm : 4 ≤ 2 * ⌈Real.log u⌉₊) (hA : 0 ≤ A)
    (hCount : ∀ j, ((band j).card : ℝ) ≤ A * 4 ^ j)
    (hStrip : ∀ j i, i ∈ band j → 0 ≤ (z i).re ∧ (z i).re ≤ 1)
    (hHeight : ∀ j i, i ∈ band j →
      (20 * (2 * ⌈Real.log u⌉₊ : ℕ) * u) * 2 ^ j ≤ |(z i).im|) :
    ∑ j ∈ range J, ∑ i ∈ band j, ‖boxMellin x H (2 * ⌈Real.log u⌉₊) (z i)‖ ≤
      2 * A * Real.exp H * u⁻¹ ^ 2 := by
  let m := 2 * ⌈Real.log u⌉₊
  have hmPos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hT : 0 < 20 * (m : ℝ) * u := by positivity
  have hcut : 8 * (m : ℝ) ≤ H * (20 * (m : ℝ) * u) := by
    nlinarith [mul_le_mul_of_nonneg_right hWidth hmPos.le]
  exact (sum_high_bands_le z band hx hH hT hm hcut hA hCount hStrip hHeight).trans
    (mul_le_mul_of_nonneg_left (cutoff_factor_le_inv_sq hu) (by positivity))

/-- Nontrivial positive-height zeros left after the analytic truncation. -/
def retained (u : ℝ) (s : ℂ) : Prop :=
  1 / 2 - 2 * Real.log (Real.log u) / Real.log u < s.re ∧ s.re < 79 / 100 ∧
    0 < s.im ∧ u ^ (43 / 50 : ℝ) < s.im ∧ s.im < 20 * (2 * ⌈Real.log u⌉₊ : ℕ) * u

/-- All distinct retained zeros form a finite set by compactness. -/
theorem finite_retained (u : ℝ) :
    {s | s ∈ riemannZetaZeros ∧ retained u s}.Finite := by
  let lo : ℝ := 1 / 2 - 2 * Real.log (Real.log u) / Real.log u
  let t : ℝ := 20 * (2 * ⌈Real.log u⌉₊ : ℕ) * u
  let R : ℝ := |lo| + 1 + |t|
  apply ((isCompact_closedBall (0 : ℂ) R).inter_riemannZetaZeros_finite).subset
  intro s hs
  obtain ⟨hzero, hlo, hhi, him, _, hHeight⟩ := hs
  refine ⟨?_, hzero⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hRe : |s.re| ≤ |lo| + 1 := by
    apply abs_le.mpr
    have h1 := neg_abs_le lo
    have h2 := abs_nonneg lo
    change lo < s.re at hlo
    constructor <;> linarith
  have hIm : |s.im| ≤ |t| := by
    rw [abs_of_pos him]
    exact hHeight.le.trans (le_abs_self _)
  exact (Complex.norm_le_abs_re_add_abs_im s).trans (add_le_add hRe hIm)

noncomputable def kernel (u γ : ℝ) : ℝ :=
  Real.sinc (γ / (8 * u)) ^ 2 *
    Real.sinc (γ / (4 * (2 * ⌈Real.log u⌉₊ : ℕ) * u)) ^ (2 * ⌈Real.log u⌉₊)

/-- The inverse cosine transform of the triangular frequency cutoff is
nonnegative. This lets a nonpositive arithmetic coefficient be bounded
using just the original spatial kernel after subtraction of low frequencies. -/
theorem triangular_cutoff_cosine_nonneg {a : ℝ} (ha : 0 < a) (r : ℝ) :
    0 ≤ ∫ v in -a..a, (1 - |v| / a) * Real.cos (r * v) := by
  let f : ℝ → ℝ := fun v => (1 - |v| / a) * Real.cos (r * v)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have heven : ∫ v in -a..0, f v = ∫ v in 0..a, f v := by
    simpa [f, mul_neg, Real.cos_neg] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := a) (f := f)).symm
  change 0 ≤ ∫ v in -a..a, f v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-a) 0)
    (hf.intervalIntegrable 0 a), heven]
  suffices h : 0 ≤ ∫ v in (0 : ℝ)..a, (1 - v / a) * Real.cos (r * v) by
    have heq : (∫ v in (0 : ℝ)..a, f v) =
        ∫ v in (0 : ℝ)..a, (1 - v / a) * Real.cos (r * v) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le ha.le] at hv
      simp [f, abs_of_nonneg hv.1]
    rw [heq]
    exact add_nonneg h h
  by_cases hr : r = 0
  · apply intervalIntegral.integral_nonneg ha.le
    intro v hv
    simp [hr, (div_le_one ha).mpr hv.2]
  · have hEq : (∫ v in (0 : ℝ)..a, (1 - v / a) * Real.cos (r * v)) =
        (1 - Real.cos (r * a)) / (a * r ^ 2) := by
      let F : ℝ → ℝ := fun v =>
        (1 - v / a) * Real.sin (r * v) / r - Real.cos (r * v) / (a * r ^ 2)
      have hder (v : ℝ) : HasDerivAt F ((1 - v / a) * Real.cos (r * v)) v := by
        have hlin := (hasDerivAt_const v (1 : ℝ)).sub ((hasDerivAt_id v).div_const a)
        have harg := (hasDerivAt_id v).const_mul r
        have hs := (Real.hasDerivAt_sin (r * v)).comp v harg
        have hc := (Real.hasDerivAt_cos (r * v)).comp v harg
        convert ((hlin.mul hs).div_const r).sub (hc.div_const (a * r ^ 2)) using 1 <;>
          first | rfl | (simp; field_simp [ha.ne', hr]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hder v)
        (Continuous.intervalIntegrable (by fun_prop) 0 a)]
      simp only [F, div_self ha.ne', sub_self, zero_mul, mul_zero, Real.cos_zero, zero_div,
        Real.sin_zero, zero_sub]
      ring
    rw [hEq]
    exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)

/-- Sum over zeros with analytic multiplicities, and over positive heights only. -/
noncomputable def zeroCorrection (u : ℝ) : ℝ :=
  2 * ∑ s ∈ (finite_retained u).toFinset,
    (analyticOrderNatAt riemannZeta s : ℝ) * u ^ (2 * s.re - 2) *
      kernel u s.im * Real.cos (2 * s.im * Real.log u)

/-- Under the Mathlib statement of RH, every retained zero has the same
factor u⁻¹. The remaining sum still contains its phase and multiplicity. -/
theorem zeroCorrection_eq_criticalLine_sum (rh : RiemannHypothesis) (u : ℝ) :
    zeroCorrection u = (2 / u) * ∑ s ∈ (finite_retained u).toFinset,
      (analyticOrderNatAt riemannZeta s : ℝ) *
        kernel u s.im * Real.cos (2 * s.im * Real.log u) := by
  unfold zeroCorrection
  have hEq :
      (∑ s ∈ (finite_retained u).toFinset,
        (analyticOrderNatAt riemannZeta s : ℝ) * u ^ (2 * s.re - 2) *
          kernel u s.im * Real.cos (2 * s.im * Real.log u)) =
      u⁻¹ * ∑ s ∈ (finite_retained u).toFinset,
        (analyticOrderNatAt riemannZeta s : ℝ) * kernel u s.im *
          Real.cos (2 * s.im * Real.log u) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have hs' : s ∈ riemannZetaZeros ∧ retained u s := (finite_retained u).mem_toFinset.mp hs
    have him : 0 < s.im := hs'.2.2.2.1
    have hnontrivial : ¬∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      simp [Complex.mul_im, Complex.add_im] at him
    have hne : s ≠ 1 := by
      rintro rfl
      simp at him
    have hre := rh s (mem_riemannZetaZeros.mp hs'.1) hnontrivial hne
    rw [hre, show (2 : ℝ) * (1 / 2) - 2 = -1 by norm_num, Real.rpow_neg_one]
    ring
  rw [hEq, div_eq_mul_inv, mul_assoc]

/-- A weighted sum on a strict interval detects a prime when it is positive.
The support or positivity assumptions needed to construct a particular test
function can be established independently of this transfer. -/
noncomputable def primeWeight (w : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ p ∈ (Ioo a b).filter Nat.Prime, w p * Real.log p

/-- The weighted Mangoldt sum splits into the prime contribution and the
contribution supported on proper prime powers. -/
theorem weighted_vonMangoldt_split (w : ℕ → ℝ) (a b : ℕ) :
    (∑ p ∈ Ioo a b, w p * ArithmeticFunction.vonMangoldt p) =
      primeWeight w a b +
        ∑ p ∈ (Ioo a b).filter (fun p => IsPrimePow p ∧ ¬ p.Prime),
          w p * ArithmeticFunction.vonMangoldt p := by
  classical
  rw [primeWeight, ← Finset.sum_filter_add_sum_filter_not (Ioo a b) Nat.Prime
    (fun p => w p * ArithmeticFunction.vonMangoldt p)]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  · symm
    apply Finset.sum_subset
    · intro p hp
      obtain ⟨hp, _, hnp⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp, hnp⟩
    · intro p hp hnmem
      obtain ⟨hp, hnp⟩ := Finset.mem_filter.mp hp
      have hnpp : ¬ IsPrimePow p := fun hpow =>
        hnmem (Finset.mem_filter.mpr ⟨hp, hpow, hnp⟩)
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnpp, mul_zero]

/-- Transfer a bound on the number of proper prime powers and on each weight
to the total correction for replacing von Mangoldt weights by prime weights. -/
theorem proper_power_weight_le {w : ℕ → ℝ} {a b : ℕ} {A C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ p ∈ Ioo a b, w p ≤ C)
    (hCount : (((Ioo a b).filter (fun p => IsPrimePow p ∧ ¬ p.Prime)).card : ℝ) ≤ A) :
    (∑ p ∈ (Ioo a b).filter (fun p => IsPrimePow p ∧ ¬ p.Prime),
      w p * ArithmeticFunction.vonMangoldt p) ≤ A * (C * Real.log b) := by
  classical
  let S := (Ioo a b).filter (fun p => IsPrimePow p ∧ ¬ p.Prime)
  have hlog : 0 ≤ Real.log (b : ℝ) := Real.log_natCast_nonneg b
  change (∑ p ∈ S, _) ≤ _
  calc
    _ ≤ ∑ _p ∈ S, C * Real.log (b : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
      have hpb : (p : ℝ) ≤ b := by exact_mod_cast hhi.le
      apply mul_le_mul (hw p (Finset.mem_filter.mp hp).1) _
        ArithmeticFunction.vonMangoldt_nonneg hC
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hp0 hpb)
    _ = (S.card : ℝ) * (C * Real.log b) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hCount (mul_nonneg hC hlog)

theorem prime_of_primeWeight_pos {w : ℕ → ℝ} {a b : ℕ}
    (h : 0 < primeWeight w a b) : ∃ p ∈ Ioo a b, p.Prime := by
  obtain ⟨p, hp⟩ := Finset.nonempty_of_ne_empty (s := (Ioo a b).filter Nat.Prime)
    (by intro he; simp [primeWeight, he] at h)
  exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩

/-- The analytic representation with a vanishing remainder and the one-sided
zero bound imply the eventual form of Oppermann, without an RH assumption. -/
theorem eventually_oppermann_of_window
    (w : ℕ → Bool → ℕ → ℝ) (err : ℕ → Bool → ℝ)
    (hLeft : ∀ᶠ n in atTop, primeWeight (w n false) (n * (n - 1)) (n ^ 2) =
      1 - zeroCorrection (gridPoint n false) + err n false)
    (hRight : ∀ᶠ n in atTop, primeWeight (w n true) (n ^ 2) (n * (n + 1)) =
      1 - zeroCorrection (gridPoint n true) + err n true)
    (hError : ∀ side, Tendsto (fun n => err n side) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ)
    (hBound : ∀ᶠ n in atTop,
      zeroCorrection (gridPoint n false) ≤ 1 - δ ∧
        zeroCorrection (gridPoint n true) ≤ 1 - δ) :
    ∀ᶠ n in atTop,
      (∃ p ∈ Ioo (n * (n - 1)) (n ^ 2), p.Prime) ∧
        (∃ p ∈ Ioo (n ^ 2) (n * (n + 1)), p.Prime) := by
  have hl := (hError false).eventually (Ioi_mem_nhds (show -δ < 0 by linarith))
  have hr := (hError true).eventually (Ioi_mem_nhds (show -δ < 0 by linarith))
  filter_upwards [hLeft, hRight, hBound, hl, hr] with n heL heR hb hl hr
  change -δ < err n false at hl
  change -δ < err n true at hr
  exact ⟨prime_of_primeWeight_pos (by rw [heL]; linarith [hb.1]),
    prime_of_primeWeight_pos (by rw [heR]; linarith [hb.2])⟩

section TypeII

open ArithmeticFunction
open scoped ArithmeticFunction Moebius zeta

private theorem log_derivation_mul (f g : ArithmeticFunction ℝ) :
    (f * g).pmul ArithmeticFunction.log =
      (f.pmul ArithmeticFunction.log) * g + f * (g.pmul ArithmeticFunction.log) := by
  ext n
  simp only [pmul_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.add_apply, log_apply,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨heq, hn⟩ := Nat.mem_divisorsAntidiagonal.mp ha
  have h1 : a.1 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at heq
    exact hn heq.symm
  have h2 : a.2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at heq
    exact hn heq.symm
  rw [← heq, Nat.cast_mul, Real.log_mul (by exact_mod_cast h1)
    (by exact_mod_cast h2)]
  ring

/-- The unrestricted Type II coefficient is the logarithmic derivative
of the Dirichlet inverse of zeta. -/
theorem moebius_mul_vonMangoldt :
    (μ : ArithmeticFunction ℝ) * Λ = -((μ : ArithmeticFunction ℝ).pmul ArithmeticFunction.log) := by
  let M : ArithmeticFunction ℝ := μ
  let Z : ArithmeticFunction ℝ := ζ
  have hUnit : (1 : ArithmeticFunction ℝ).pmul ArithmeticFunction.log = 0 := by
    ext n
    by_cases h : n = 1 <;> simp [pmul_apply, h]
  have hZ : Z.pmul ArithmeticFunction.log = ArithmeticFunction.log := by
    ext n
    by_cases h : n = 0 <;> simp [Z, h]
  have hMZ : M * Z = 1 := coe_moebius_mul_coe_zeta
  have hZM : Z * M = 1 := coe_zeta_mul_coe_moebius
  have h := log_derivation_mul M Z
  rw [hMZ, hUnit, hZ] at h
  have h' : M * ArithmeticFunction.log = -(M.pmul ArithmeticFunction.log * Z) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_comm] using h.symm
  change M * Λ = -(M.pmul ArithmeticFunction.log)
  calc
    M * Λ = (M * ArithmeticFunction.log) * M := by
      rw [mul_assoc, log_mul_moebius_eq_vonMangoldt]
    _ = -((M.pmul ArithmeticFunction.log * Z) * M) := by
      rw [h']
      exact _root_.neg_mul (M.pmul ArithmeticFunction.log * Z) M
    _ = _ := by rw [mul_assoc, hZM, mul_one]

/-- Truncation of an arithmetic function to arguments at most B. -/
noncomputable def truncateAt (B : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ B then f n else 0, by simp⟩

/-- Vaughan's convolution identity with the same truncations used in the
Poisson decomposition. -/
theorem vaughan_decomposition (U V : ℕ) :
    let M : ArithmeticFunction ℝ := μ
    let Z : ArithmeticFunction ℝ := ζ
    Λ = truncateAt V Λ + truncateAt U M * ArithmeticFunction.log -
      truncateAt U M * truncateAt V Λ * Z +
      ((M - truncateAt U M) * (Λ - truncateAt V Λ)) * Z := by
  let M : ArithmeticFunction ℝ := μ
  let Z : ArithmeticFunction ℝ := ζ
  let MU := truncateAt U M
  let LV := truncateAt V Λ
  change Λ = LV + MU * ArithmeticFunction.log - MU * LV * Z +
    ((M - MU) * (Λ - LV)) * Z
  have hMZ : M * Z = 1 := coe_moebius_mul_coe_zeta
  have hLZ : Λ * Z = ArithmeticFunction.log := vonMangoldt_mul_zeta
  symm
  calc
    _ = LV + MU * ArithmeticFunction.log + (M * Z) * Λ - (M * Z) * LV -
        MU * (Λ * Z) := by ring
    _ = _ := by rw [hMZ, hLZ, one_mul, one_mul]; abel

/-- Splitting both Möbius factors in `μ * ζ * μ = μ` gives a short
convolution and one term with two factors above the cutoff. -/
theorem moebius_truncated_decomposition (U : ℕ) :
    let M : ArithmeticFunction ℝ := μ
    let Z : ArithmeticFunction ℝ := ζ
    let L := truncateAt U M
    M = 2 * L - L * L * Z + (M - L) * (M - L) * Z := by
  let M : ArithmeticFunction ℝ := μ
  let Z : ArithmeticFunction ℝ := ζ
  let L := truncateAt U M
  change M = 2 * L - L * L * Z + (M - L) * (M - L) * Z
  have hMZ : M * Z = 1 := coe_moebius_mul_coe_zeta
  symm
  calc
    _ = 2 * L + (M * Z) * M - 2 * ((M * Z) * L) := by ring
    _ = M := by rw [hMZ, one_mul, one_mul]; abel

/-- The fivefold convolution identity underlying the Type I and Type II
splits at the longer divisor cutoff. -/
theorem moebius_fivefold_truncated_decomposition (U : ℕ) :
    let M : ArithmeticFunction ℝ := μ
    let Z : ArithmeticFunction ℝ := ζ
    let L := truncateAt U M
    M = 5 * L - 10 * L ^ 2 * Z + 10 * L ^ 3 * Z ^ 2 -
      5 * L ^ 4 * Z ^ 3 + L ^ 5 * Z ^ 4 + (M - L) ^ 5 * Z ^ 4 := by
  let M : ArithmeticFunction ℝ := μ
  let Z : ArithmeticFunction ℝ := ζ
  let L := truncateAt U M
  change M = 5 * L - 10 * L ^ 2 * Z + 10 * L ^ 3 * Z ^ 2 -
      5 * L ^ 4 * Z ^ 3 + L ^ 5 * Z ^ 4 + (M - L) ^ 5 * Z ^ 4
  have hMZ : M * Z = 1 := coe_moebius_mul_coe_zeta
  symm
  calc
    _ = (M * Z) ^ 4 * M + 5 * (1 - (M * Z) ^ 4) * L +
        10 * ((M * Z) ^ 3 - 1) * (L ^ 2 * Z) +
        10 * (1 - (M * Z) ^ 2) * (L ^ 3 * Z ^ 2) +
        5 * ((M * Z) - 1) * (L ^ 4 * Z ^ 3) := by ring
    _ = M := by simp [hMZ]

/-- Beyond U*V the cross term between the two finite truncations vanishes.
This leaves the log-Möbius term and two short convolutions in the
coefficient to which Poisson summation is applied. -/
theorem typeII_coefficient_decomposition {U V q : ℕ} (hq : U * V < q) :
    let M : ArithmeticFunction ℝ := μ
    ((M - truncateAt U M) * (Λ - truncateAt V Λ)) q =
      -(μ q : ℝ) * Real.log q - (truncateAt U M * Λ) q -
        (M * truncateAt V Λ) q := by
  dsimp only
  have hcross : (truncateAt U (μ : ArithmeticFunction ℝ) * truncateAt V Λ) q = 0 := by
    rw [ArithmeticFunction.mul_apply]
    apply Finset.sum_eq_zero
    intro a ha
    have heq := (Nat.mem_divisorsAntidiagonal.mp ha).1
    by_cases hu : a.1 ≤ U
    · have hv : ¬ a.2 ≤ V := fun h =>
        (not_le_of_gt hq) (heq ▸ Nat.mul_le_mul hu h)
      simp [truncateAt, hv]
    · simp [truncateAt, hu]
  have hexpand :
      ((μ : ArithmeticFunction ℝ) - truncateAt U (μ : ArithmeticFunction ℝ)) *
          (Λ - truncateAt V Λ) =
        ((μ : ArithmeticFunction ℝ) * Λ - truncateAt U (μ : ArithmeticFunction ℝ) * Λ) -
          ((μ : ArithmeticFunction ℝ) * truncateAt V Λ -
            truncateAt U (μ : ArithmeticFunction ℝ) * truncateAt V Λ) := by
    rw [_root_.mul_sub, _root_.sub_mul, _root_.sub_mul]
  rw [hexpand, moebius_mul_vonMangoldt]
  simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    pmul_apply, log_apply, intCoe_apply, hcross, neg_zero, add_zero, neg_mul]

/-- The von Mangoldt function restricted to primes, used as the long prime
factor in the Type II sum. -/
noncomputable def primePart : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Prime then Λ n else 0, by simp⟩

/-- The von Mangoldt function restricted to nonprimes, so its nonzero values
are exactly the proper prime powers. -/
noncomputable def properPowerPart : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Prime then 0 else Λ n, by simp⟩

theorem primePart_add_properPowerPart : primePart + properPowerPart = Λ := by
  ext n
  rw [ArithmeticFunction.add_apply]
  change (if n.Prime then Λ n else 0) + (if n.Prime then 0 else Λ n) = Λ n
  by_cases hn : n.Prime <;> simp [hn]

private theorem truncateAt_add (B : ℕ) (f g : ArithmeticFunction ℝ) :
    truncateAt B (f + g) = truncateAt B f + truncateAt B g := by
  ext n
  rw [ArithmeticFunction.add_apply]
  change (if n ≤ B then (f + g) n else 0) =
    (if n ≤ B then f n else 0) + (if n ≤ B then g n else 0)
  by_cases hn : n ≤ B <;> simp [ArithmeticFunction.add_apply, hn]

/-- Exact Type II split before estimating the proper-prime-power error. -/
theorem typeII_prime_power_split (U V : ℕ) :
    let M : ArithmeticFunction ℝ := (μ : ArithmeticFunction ℝ) - truncateAt U μ
    M * (Λ - truncateAt V Λ) =
      M * (primePart - truncateAt V primePart) +
        M * (properPowerPart - truncateAt V properPowerPart) := by
  dsimp only
  rw [← _root_.mul_add, ← primePart_add_properPowerPart, truncateAt_add]
  abel

/-- Multiples in a strict-left, weak-right interval. The boundary term is
necessary even in an interval shorter than the modulus. -/
theorem interval_multiples_card_le {a b d : ℕ} (hab : a ≤ b) (hd : 0 < d) :
    (((Ioc a b).filter fun n => d ∣ n).card : ℝ) ≤
      ((b : ℝ) - a) / d + 1 := by
  have hmod : ((Ioc a b).filter fun n => d ∣ n) =
      (Ioc a b).filter fun n => n ≡ 0 [MOD d] := by
    ext n
    simp [Nat.modEq_zero_iff_dvd]
  rw [hmod]
  have h := Nat.Ioc_filter_modEq_card a b hd 0
  simp only [Nat.cast_zero, sub_zero] at h
  have hcast : (((Ioc a b).filter fun n => n ≡ 0 [MOD d]).card : ℚ) =
      (max (⌊(b : ℚ) / d⌋ - ⌊(a : ℚ) / d⌋) (0 : ℤ) : ℤ) := by
    exact_mod_cast h
  have hQ : (((Ioc a b).filter fun n => n ≡ 0 [MOD d]).card : ℚ) ≤
      ((b : ℚ) - a) / d + 1 := by
    rw [hcast, Int.cast_max, Int.cast_sub, Int.cast_zero, sub_div]
    apply max_le
    · linarith [Int.floor_le ((b : ℚ) / d), Int.lt_floor_add_one ((a : ℚ) / d)]
    · have hdiv : (a : ℚ) / d ≤ (b : ℚ) / d :=
        div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)
      linarith
  have hr := Rat.cast_le (K := ℝ) |>.mpr hQ
  push_cast at hr
  exact hr

/-- A finite weighted form of the divisor count. This gives the reciprocal
sum and the boundary term separately when the divisors are proper powers. -/
theorem weighted_interval_incidence_le {a b : ℕ} (hab : a ≤ b)
    (s : Finset ℕ) (hpos : ∀ d ∈ s, 0 < d) (w : ℕ → ℝ)
    (hw : ∀ d ∈ s, 0 ≤ w d) :
    (∑ d ∈ s, ∑ _n ∈ (Ioc a b).filter (fun n => d ∣ n), w d) ≤
      ∑ d ∈ s, w d * (((b : ℝ) - a) / d + 1) := by
  apply Finset.sum_le_sum
  intro d hd
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (interval_multiples_card_le hab (hpos d hd)) (hw d hd)

/-- Repetition of the prime factor in the Type II triple forces a square
divisor, to which the sparse divisor count is applied. -/
theorem sq_dvd_typeII_of_repeated_factor {d p k : ℕ} (h : p ∣ d ∨ p ∣ k) :
    p ^ 2 ∣ d * p * k := by
  rcases h with ⟨d', rfl⟩ | ⟨k', rfl⟩
  · exact ⟨d' * k, by ring⟩
  · exact ⟨d * k', by ring⟩

/-- For fixed cofactor (m), candidate square roots at or above (R)
are separated by the minimum consecutive-square spacing. -/
theorem square_cofactor_card_le {a b m R : ℕ} (hm : 0 < m) (hR : 0 < R)
    (s : Finset ℕ) (hs : ∀ p ∈ s, R ≤ p ∧ a < p ^ 2 * m ∧ p ^ 2 * m ≤ b) :
    s.card ≤ (b - a) / (2 * R * m) + 1 := by
  classical
  by_cases he : s.Nonempty
  · let lo := s.min' he
    have hlo := hs lo (Finset.min'_mem s he)
    rw [← Finset.card_range ((b - a) / (2 * R * m) + 1)]
    apply Finset.card_le_card_of_injOn (fun p : ℕ => p - lo)
    · intro p hp
      change p - lo ∈ Finset.range ((b - a) / (2 * R * m) + 1)
      rw [Finset.mem_range]
      have hpBounds := hs p hp
      have hlp : lo ≤ p := Finset.min'_le s p hp
      have hstep : (p - lo) * (2 * R * m) ≤ p ^ 2 * m - lo ^ 2 * m := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlp
        have hmult := Nat.mul_le_mul_right (k * m) hlo.1
        simp only [Nat.add_sub_cancel_left]
        apply Nat.le_sub_of_add_le
        nlinarith [Nat.zero_le (k ^ 2 * m)]
      have hbound : (p - lo) * (2 * R * m) ≤ b - a :=
        hstep.trans (tsub_le_tsub hpBounds.2.2 hlo.2.1.le)
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).mpr hbound)
    · intro p hp q hq h
      have hp' : lo ≤ p := Finset.min'_le s p hp
      have hq' : lo ≤ q := Finset.min'_le s q hq
      change p - lo = q - lo at h
      omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

/-- Once repeated prime factors are removed, the Möbius sign in the
Type II coefficient depends only on the grouped divisor q. -/
theorem moebius_sum_of_single_prime_factors (q : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ q ∧ ¬p ∣ q / p) :
    (∑ p ∈ s, (μ (q / p) : ℝ) * Real.log p) =
      -(μ q : ℝ) * ∑ p ∈ s, Real.log p := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hprime, hdvd, hsingle⟩ := hs p hp
  have hq : p * (q / p) = q := Nat.mul_div_cancel' hdvd
  have hm : μ q = -μ (q / p) := calc
    μ q = μ (p * (q / p)) := congrArg (fun n => μ n) hq.symm
    _ = μ p * μ (q / p) := isMultiplicative_moebius.map_mul_of_coprime
      (hprime.coprime_iff_not_dvd.mpr hsingle)
    _ = _ := by rw [moebius_apply_prime hprime, neg_one_mul]
  have hm' : (μ (q / p) : ℝ) = -(μ q : ℝ) := by
    rw [hm, Int.cast_neg, neg_neg]
  rw [hm']

/-- In the alternative squarefree-product split the sign can instead
be collected on the whole product and the remaining cofactor. -/
theorem moebius_typeII_sign_of_squarefree {d p k : ℕ} (hp : p.Prime)
    (h : Squarefree (d * p * k)) :
    μ d = -μ (d * p * k) * μ k := by
  have hdp : Squarefree (d * p) := h.squarefree_of_dvd (dvd_mul_right (d * p) k)
  have hk : Squarefree k := h.squarefree_of_dvd (dvd_mul_left k (d * p))
  have hks : μ k * μ k = 1 := by
    simpa [pow_two] using moebius_sq_eq_one_of_squarefree hk
  rw [isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul h),
    isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hdp),
    moebius_apply_prime hp]
  calc
    μ d = μ d * (μ k * μ k) := by rw [hks, mul_one]
    _ = _ := by ring

/-- Pair the divisors that omit a prime with the divisors that contain it.
The difference on the right is what remains for a nonconstant cutoff. -/
theorem moebius_divisor_pairing {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m)
    (w : ℕ → ℝ) :
    (∑ k ∈ (p * m).divisors, (μ k : ℝ) * w k) =
      ∑ k ∈ m.divisors, (μ k : ℝ) * (w k - w (p * k)) := by
  have hco := hp.coprime_iff_not_dvd.mpr hpm
  rw [hco.divisors_mul, Finset.sum_map]
  change (∑ x ∈ (p.divisors ×ˢ m.divisors).attach,
    (μ (x.val.1 * x.val.2) : ℝ) * w (x.val.1 * x.val.2)) = _
  rw [Finset.sum_attach (f := fun x : ℕ × ℕ =>
    (μ (x.1 * x.2) : ℝ) * w (x.1 * x.2)), Finset.sum_product,
    hp.divisors, Finset.sum_insert (by simpa using hp.ne_one.symm),
    Finset.sum_singleton]
  simp only [one_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hkd := (Nat.mem_divisors.mp hk).1
  rw [isMultiplicative_moebius.map_mul_of_coprime (hco.coprime_dvd_right hkd),
    moebius_apply_prime hp, Int.cast_mul, Int.cast_neg, Int.cast_one]
  ring

/-- Complementation within an even squarefree cofactor reduces a symmetric
cutoff to the divisors containing the marked prime. -/
theorem symmetric_marked_divisor_sum {p m : ℕ} (hp : p.Prime)
    (hpm : ¬ p ∣ m) (hm : Squarefree m) (hm1 : m ≠ 1) (he : μ m = 1)
    (w : ℕ → ℝ) (hs : ∀ d ∈ m.divisors, w (m / d) = 1 - w (p * d)) :
    -(∑ d ∈ (p*m).divisors, (μ d : ℝ) * w d) =
      2 * ∑ d ∈ m.divisors, (μ d : ℝ) * w (p*d) := by
  have hz : (∑ d ∈ m.divisors, (μ d : ℝ)) = 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
    simp [hm1]
  have hw : (∑ d ∈ m.divisors, (μ d : ℝ) * w d) =
      ∑ d ∈ m.divisors, (μ d : ℝ) * (1 - w (p*d)) := by
    rw [← Nat.sum_div_divisors m (fun d => (μ d : ℝ) * w d)]
    apply Finset.sum_congr rfl
    intro d hd
    have hdm := (Nat.mem_divisors.mp hd).1
    have hprod := Nat.mul_div_cancel' hdm
    have hsq : Squarefree (d * (m / d)) := hprod.symm ▸ hm
    have hu : μ d * μ (m / d) = 1 := by
      rw [← isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hsq),
        hprod, he]
    have hdd : μ d * μ d = 1 := by
      simpa [pow_two] using moebius_sq_eq_one_of_squarefree (hm.squarefree_of_dvd hdm)
    have heq : μ (m / d) = μ d := by
      calc
        _ = (μ d * μ d) * μ (m / d) := by rw [hdd, one_mul]
        _ = μ d := by rw [mul_assoc, hu, mul_one]
    rw [heq, hs d hd]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hz] at hw
  rw [moebius_divisor_pairing hp hpm]
  simp only [mul_sub, Finset.sum_sub_distrib, hw]
  ring

/-- The two-step difference of the positive part is nonnegative. -/
theorem two_small_prime_ramp {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ max x 0 - max (x-a) 0 - max (x-b) 0 + max (x-a-b) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

set_option maxHeartbeats 800000 in
/-- With three active primes the signed contribution is
a piecewise linear function of their logarithms. -/
theorem three_small_prime_ramp {x a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ x) :
    x - (x-a) - (x-b) - (x-c) + max (x-a-b) 0 + max (x-a-c) 0 +
      max (x-b-c) 0 - max (x-a-b-c) 0 =
      max (a+b+c-2*x) 0 - max 0 (min (a+b+c-x) (min a (min (x-c) (2*x-a-b-c)))) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- If a fifth-order contribution in the outer band is negative, the
second-largest exponent q lies strictly between p - 1/10 and 9/20. -/
theorem five_factor_negative_band {p q a b c x : ℝ}
    (hx : x = 11/20 - p) (ht : p + q + a + b + c = 1)
    (hneg : max (a+b+c-2*x) 0 - max 0 (min (a+b+c-x)
      (min a (min (x-c) (2*x-a-b-c)))) < 0) :
    p - 1/10 < q ∧ q < 9/20 := by
  have hpos : 0 < min (a+b+c-x) (min a (min (x-c) (2*x-a-b-c))) := by
    by_contra! h
    rw [max_eq_left h] at hneg
    linarith [le_max_right (a+b+c-2*x) 0]
  simp only [lt_min_iff] at hpos
  constructor <;> linarith [hpos.1, hpos.2.2.2]

/-- Overlap of a divisor interval with the logarithmic cutoff band. -/
noncomputable def bandOverlap (a s : ℝ) : ℝ :=
  max 0 (min (s+a) (11/20) - max s (9/20))

theorem bandOverlap_reflect (a s : ℝ) :
    bandOverlap a (1-a-s) = bandOverlap a s := by
  unfold bandOverlap
  congr 1
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- For a box of exponents the minimum overlap occurs at a left or
right endpoint, with the smallest allowed width. -/
theorem bandOverlap_box_lower {a b s l r : ℝ}
    (ha : a ≤ b) (hl : l ≤ s) (hr : s ≤ r) :
    min (bandOverlap a l) (bandOverlap a r) ≤ bandOverlap b s := by
  unfold bandOverlap
  by_cases h : s ≤ 9/20
  · apply (min_le_left _ _).trans
    apply max_le_max le_rfl
    rw [max_eq_right (hl.trans h), max_eq_right h]
    exact sub_le_sub (min_le_min (add_le_add hl ha) le_rfl) le_rfl
  · apply (min_le_right _ _).trans
    apply max_le_max le_rfl
    rw [max_eq_left (by linarith : 9/20 ≤ r), max_eq_left (by linarith : 9/20 ≤ s)]
    simp only [min_def]
    split_ifs <;> linarith

/-- The cofactor has four primes with exponents b,c,q,p. Complementing
divisors inside it reduces the loss to three pairs minus four singles. -/
theorem five_factor_overlap_identity {a b c q p : ℝ}
    (hs : a+b+c+q+p = 1) (ha : a ≤ 9/20) :
    let L := bandOverlap a
    L 0 - (L b + L c + L q + L p) +
      (L (b+c) + L (b+q) + L (b+p) + L (c+q) + L (c+p) + L (q+p)) -
      (L (b+c+q) + L (b+c+p) + L (b+q+p) + L (c+q+p)) + L (b+c+q+p) =
      2 * ((L (b+c) + L (b+q) + L (c+q)) - (L b + L c + L q + L p)) := by
  dsimp only
  have hz : bandOverlap a 0 = 0 := by
    unfold bandOverlap
    exact max_eq_left (by linarith [min_le_left (0+a) (11/20 : ℝ), le_max_right 0 (9/20 : ℝ)])
  have refl (s t : ℝ) (he : s+t = 1-a) : bandOverlap a s = bandOverlap a t := by
    rw [show s = 1-a-t by linarith, bandOverlap_reflect]
  rw [refl (b+c+q+p) 0 (by linarith), refl (b+c+q) p (by linarith),
    refl (b+c+p) q (by linarith), refl (b+q+p) c (by linarith),
    refl (c+q+p) b (by linarith), refl (b+p) (c+q) (by linarith),
    refl (c+p) (b+q) (by linarith), refl (q+p) (b+c) (by linarith), hz]
  ring

/-- On a fixed coprime divisor slice, the upper Möbius sum depends only on
cofactor divisors that cross the cutoff when multiplied by the full slice divisor. -/
theorem upper_moebius_divisor_slice {a m : ℕ} (ha : a ≠ 1) (ham : a.Coprime m) (K : ℕ) :
    (∑ k ∈ (a * m).divisors, (μ k : ℝ) * (if K < k then 1 else 0)) =
      -∑ b ∈ a.divisors, ∑ d ∈ m.divisors,
        (μ b : ℝ) * (μ d : ℝ) * (if K < a * d ∧ b * d ≤ K then 1 else 0) := by
  let w (b d : ℕ) : ℝ := if K < b * d then 1 else 0
  have haSum : (∑ b ∈ a.divisors, (μ b : ℝ)) = 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
    simp [ha]
  have hbaseline :
      (∑ b ∈ a.divisors, ∑ d ∈ m.divisors, (μ b : ℝ) * ((μ d : ℝ) * w a d)) = 0 := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, haSum, zero_mul]
  calc
    _ = ∑ b ∈ a.divisors, ∑ d ∈ m.divisors, (μ b : ℝ) * ((μ d : ℝ) * w b d) := by
      rw [ham.divisors_mul, Finset.sum_map]
      change (∑ x ∈ (a.divisors ×ˢ m.divisors).attach,
        (μ (x.val.1 * x.val.2) : ℝ) * w x.val.1 x.val.2) = _
      rw [Finset.sum_attach (f := fun x : ℕ × ℕ => (μ (x.1 * x.2) : ℝ) * w x.1 x.2),
        Finset.sum_product]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro d hd
      rw [isMultiplicative_moebius.map_mul_of_coprime
        ((ham.coprime_dvd_left (Nat.mem_divisors.mp hb).1).coprime_dvd_right
          (Nat.mem_divisors.mp hd).1), Int.cast_mul, mul_assoc]
    _ = ∑ b ∈ a.divisors, ∑ d ∈ m.divisors,
      ((μ b : ℝ) * ((μ d : ℝ) * w b d) - (μ b : ℝ) * ((μ d : ℝ) * w a d)) := by
      simp_rw [Finset.sum_sub_distrib]
      rw [hbaseline, sub_zero]
    _ = _ := by
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro d _
      have hba := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hb).2)
        (Nat.mem_divisors.mp hb).1
      by_cases hb' : K < b * d
      · have ha' := hb'.trans_le (Nat.mul_le_mul_right d hba)
        simp [w, hb', ha', not_le_of_gt hb']
      · by_cases ha' : K < a * d
        · simp [w, hb', ha', le_of_not_gt hb']
        · simp [w, hb', ha']

/-- The two Type II constraints can be applied directly to the cofactor,
without taking floors of the two cutoffs. -/
theorem cofactor_window_iff {p m k U Q : ℕ} (hk : k ∣ m) (hk0 : 0 < k) :
    (U < m / k ∧ Q < p * (m / k)) ↔ (U * k < m ∧ Q * k < p * m) := by
  have hmk : m / k * k = m := Nat.div_mul_cancel hk
  have hleft : U < m / k ↔ U * k < m := by
    nth_rw 2 [← hmk]
    exact (Nat.mul_lt_mul_right hk0).symm
  have hright : Q < p * (m / k) ↔ Q * k < p * m := calc
    _ ↔ Q * k < (p * (m / k)) * k := (Nat.mul_lt_mul_right hk0).symm
    _ ↔ _ := by rw [mul_assoc, hmk]
  exact and_congr hleft hright

/-- A sharp cutoff in the paired divisor sum retains only the crossing
divisors. For the two Type II cutoffs they lie on the boundary shell. -/
theorem moebius_cofactor_boundary {s m U Q P : ℕ}
    (hs : s.Prime) (hsm : ¬ s ∣ m) :
    (∑ k ∈ (s * m).divisors, (μ k : ℝ) *
      (if U * k < s * m ∧ Q * k < P * (s * m) then 1 else 0)) =
    ∑ k ∈ m.divisors,
      if (U * k < s * m ∧ Q * k < P * (s * m)) ∧
          ¬ (U * (s * k) < s * m ∧ Q * (s * k) < P * (s * m))
      then (μ k : ℝ) else 0 := by
  rw [moebius_divisor_pairing hs hsm]
  apply Finset.sum_congr rfl
  intro k _
  have hle : k ≤ s * k := by simpa using Nat.mul_le_mul_right k hs.one_lt.le
  have himp : (U * (s * k) < s * m ∧ Q * (s * k) < P * (s * m)) →
      (U * k < s * m ∧ Q * k < P * (s * m)) :=
    fun h => ⟨(Nat.mul_le_mul_left U hle).trans_lt h.1,
      (Nat.mul_le_mul_left Q hle).trans_lt h.2⟩
  by_cases h1 : U * k < s * m ∧ Q * k < P * (s * m)
  · by_cases h2 : U * (s * k) < s * m ∧ Q * (s * k) < P * (s * m) <;>
      simp [h1, h2]
  · simp [h1, mt himp h1]

/-- On the complementary-divisor side the boundary is independent of the
size of the product. The negative sign comes from the factor `s`. -/
theorem moebius_complementary_boundary {s b U Q P : ℕ}
    (hs : s.Prime) (hsb : ¬ s ∣ b) :
    (∑ d ∈ (s * b).divisors, (μ d : ℝ) *
      (if U < d ∧ Q < P * d then 1 else 0)) =
    -(∑ d ∈ b.divisors,
      if (U < s * d ∧ Q < P * (s * d)) ∧ ¬ (U < d ∧ Q < P * d)
      then (μ d : ℝ) else 0) := by
  rw [moebius_divisor_pairing hs hsb, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d _
  have hle : d ≤ s * d := by simpa using Nat.mul_le_mul_right d hs.one_lt.le
  have himp : (U < d ∧ Q < P * d) → (U < s * d ∧ Q < P * (s * d)) :=
    fun h => ⟨h.1.trans_le hle, h.2.trans_le (Nat.mul_le_mul_left P hle)⟩
  by_cases h1 : U < d ∧ Q < P * d
  · simp [h1, himp h1]
  · by_cases h2 : U < s * d ∧ Q < P * (s * d) <;> simp [h1, h2]

/-- If one is the only divisor on the complementary boundary, the
contribution of the marked prime is exactly minus its logarithmic weight. -/
theorem moebius_complementary_boundary_eq_neg_one {s b U Q P : ℕ}
    (hs : s.Prime) (hsb : ¬ s ∣ b) (hb : b ≠ 0)
    (h1 : ¬ (U < 1 ∧ Q < P)) (hs' : U < s ∧ Q < P * s)
    (hrest : ∀ d ∈ b.divisors, d ≠ 1 → U < d ∧ Q < P * d) :
    (∑ d ∈ (s * b).divisors, (μ d : ℝ) *
      (if U < d ∧ Q < P * d then 1 else 0)) = -1 := by
  rw [moebius_complementary_boundary hs hsb]
  congr 1
  rw [Finset.sum_eq_single 1]
  · simp only [mul_one]
    rw [if_pos ⟨hs', h1⟩, moebius_apply_one, Int.cast_one]
  · intro d hd hne
    simp [hrest d hd hne]
  · simp [Nat.mem_divisors, hb]

/-- For a product of two large primes, the complementary divisor `1` is
the sole crossing divisor for either choice of marked prime. -/
theorem moebius_marked_semiprime_coefficient {p q U Q : ℕ}
    (hq : q.Prime) (hU : 1 ≤ U) (hUq : U < q) (hQ : Q < p * q) :
    (∑ d ∈ q.divisors, (μ d : ℝ) *
      (if U < d ∧ Q < p * d then 1 else 0)) = -1 := by
  have hq1 : ¬ q ∣ 1 := fun h => hq.ne_one (Nat.dvd_one.mp h)
  have h := moebius_complementary_boundary_eq_neg_one (s := q) (b := 1)
    (P := p) hq hq1 one_ne_zero (fun h => (not_lt_of_ge hU) h.1) ⟨hUq, hQ⟩
    (fun d hd hne => (hne (Nat.dvd_one.mp (Nat.mem_divisors.mp hd).1)).elim)
  simpa only [mul_one] using h

/-- The two marked-prime contributions of a squarefree semiprime sum to
minus the logarithm of the product. -/
theorem semiprime_high_typeII_coefficient {p q U V Q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hU : 1 ≤ U)
    (hUp : U < p) (hUq : U < q) (hVp : V < p) (hVq : V < q) (hQ : Q < p * q) :
    (∑ r ∈ (p * q).primeFactors, if V < r then Real.log (r : ℝ) *
      (∑ d ∈ (p * q / r).divisors, (μ d : ℝ) *
        (if U < d ∧ Q < r * d then 1 else 0)) else 0) = -Real.log (↑(p * q) : ℝ) := by
  have hr : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    simp
  rw [hr, Finset.sum_insert (by simpa using hpq), Finset.sum_singleton,
    if_pos hVp, if_pos hVq, Nat.mul_div_cancel_left q hp.pos, Nat.mul_div_cancel p hq.pos,
    moebius_marked_semiprime_coefficient hq hU hUq hQ,
    moebius_marked_semiprime_coefficient hp hU hUp (by simpa [mul_comm] using hQ),
    Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero)]
  ring

/-- Swapping complementary divisors puts the sign of the squarefree
logarithmic convolution on the whole product. -/
theorem squarefree_moebius_log_swap {t : ℕ} (ht : Squarefree t) (w : ℕ → ℝ) :
    (∑ d ∈ t.divisors, (μ d : ℝ) * w d * Real.log (t / d : ℕ)) =
    (μ t : ℝ) * ∑ k ∈ t.divisors, (μ k : ℝ) * w (t / k) * Real.log (k : ℝ) := by
  rw [← Nat.sum_div_divisors t (fun k =>
    (μ k : ℝ) * w (t / k) * Real.log (k : ℝ)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hdt, ht0⟩ := Nat.mem_divisors.mp hd
  have heq : d * (t / d) = t := Nat.mul_div_cancel' hdt
  have hk0 : 0 < t / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hdt)
    (Nat.pos_of_mem_divisors hd)
  have hdiv : t / (t / d) = d := by
    simpa only [heq] using Nat.mul_div_cancel d hk0
  have hsq : Squarefree (d * (t / d)) := by simpa only [heq] using ht
  have hkt := hsq.squarefree_of_dvd (dvd_mul_left (t / d) d)
  have hs : μ (t / d) * μ (t / d) = 1 := by
    simpa [pow_two] using moebius_sq_eq_one_of_squarefree hkt
  have hm : μ t * μ (t / d) = μ d := by
    calc
      _ = μ (d * (t / d)) * μ (t / d) := by rw [heq]
      _ = μ d * (μ (t / d) * μ (t / d)) := by
        rw [isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hsq),
          mul_assoc]
      _ = μ d := by rw [hs, mul_one]
  rw [hdiv]
  calc
    _ = (↑(μ t * μ (t / d)) : ℝ) * w d * Real.log (t / d : ℕ) := by rw [hm]
    _ = _ := by push_cast; ring

/-- If the cutoff lies between a large prime and its cofactor, the truncated
sum captures exactly the full logarithmic Möbius sum of the cofactor. -/
theorem truncated_moebius_log_of_large_prime {s m B : ℕ} (hs : s.Prime)
    (hsm : ¬ s ∣ m) (hm : 0 < m) (hmB : m ≤ B) (hBs : B < s) :
    (∑ k ∈ (s * m).divisors, (μ k : ℝ) *
      (if k ≤ B then Real.log (k : ℝ) else 0)) = -Λ m := by
  rw [moebius_divisor_pairing hs hsm, ← sum_moebius_mul_log_eq]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.le_of_dvd hm (Nat.mem_divisors.mp hk).1
  have hsk : s ≤ s * k := by
    simpa using Nat.mul_le_mul_left s (Nat.pos_of_mem_divisors hk)
  simp [hkm.trans hmB, not_le.mpr (hBs.trans_le hsk), ArithmeticFunction.log_apply]

/-- At the midpoint cutoff a prime above the square root leaves only the
von Mangoldt value of its cofactor. -/
theorem midpoint_log_coefficient_large_prime {s m B : ℕ} (hs : s.Prime)
    (ht : Squarefree (s * m)) (hlo : B * B < s * m)
    (hhi : s * m < (B + 1) * (B + 1)) (hBs : B < s) :
    (∑ d ∈ (s * m).divisors, (μ d : ℝ) *
      (if B < d then Real.log (s * m / d : ℕ) else 0)) =
    -(μ (s * m) : ℝ) * Λ m := by
  have hm : 0 < m := by
    by_contra! h
    simp [show m = 0 by omega] at hlo
  have hmB : m ≤ B := by
    by_contra! h
    exact (not_le_of_gt hhi) (Nat.mul_le_mul (by omega) (by omega))
  have hsm : ¬ s ∣ m := hs.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul ht)
  have hsum := squarefree_moebius_log_swap ht (fun d => if B < d then 1 else 0)
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul] at hsum
  simp only [mul_ite, mul_zero]
  rw [hsum, neg_mul, ← mul_neg]
  congr 1
  rw [← truncated_moebius_log_of_large_prime hs hsm hm hmB hBs]
  apply Finset.sum_congr rfl
  intro k hk
  have heq : k * (s * m / k) = s * m := Nat.mul_div_cancel' (Nat.mem_divisors.mp hk).1
  have hcut : B < s * m / k ↔ k ≤ B := by
    constructor
    · intro h
      by_contra! hk'
      have hge : (B + 1) * (B + 1) ≤ k * (s * m / k) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact (not_le_of_gt hhi) (heq ▸ hge)
    · intro h
      by_contra! hq
      have hle : k * (s * m / k) ≤ B * B := Nat.mul_le_mul h hq
      exact (not_le_of_gt hlo) (heq ▸ hle)
  simp only [hcut, mul_ite, mul_zero]

/-- A prime above the cutoff also isolates its cofactor when the product
is not squarefree. The cofactor can therefore be a higher prime power. -/
theorem log_coefficient_of_large_prime {s m B : ℕ} (hs : s.Prime)
    (hm : 0 < m) (hmB : m ≤ B) (hBs : B < s) :
    (∑ d ∈ (s * m).divisors, (μ d : ℝ) *
      (if B < d then Real.log (s * m / d : ℕ) else 0)) = -Λ m := by
  have hsm : ¬ s ∣ m := fun h => (not_le_of_gt hBs) ((Nat.le_of_dvd hm h).trans hmB)
  rw [moebius_divisor_pairing hs hsm]
  have hlog : (∑ d ∈ m.divisors, (μ d : ℝ) * Real.log (m / d : ℕ)) = Λ m := by
    simp only [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply,
      ArithmeticFunction.log_apply, ArithmeticFunction.intCoe_apply]
    exact (Nat.sum_divisorsAntidiagonal fun i j => (μ i : ℝ) * Real.log (j : ℝ)).symm
  rw [← hlog, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hdm := (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1).trans hmB
  have hsd : s ≤ s * d := by
    simpa using Nat.mul_le_mul_left s (Nat.pos_of_mem_divisors hd)
  simp [not_lt_of_ge hdm, hBs.trans_le hsd, Nat.mul_div_mul_left m d hs.pos, mul_neg]

/-- With an odd number of prime factors, the centered logarithmic weight
has equal contributions from the two sides of the divisor midpoint. -/
theorem odd_squarefree_centered_log_split {t : ℕ} (ht : Squarefree t)
    (hodd : μ t = -1) :
    2 * (∑ d ∈ t.divisors, if t / d < d then (μ d : ℝ) *
      (Real.log (t / d : ℕ) - Real.log (t : ℝ) / 2) else 0) = Λ t := by
  let f (d : ℕ) : ℝ := (μ d : ℝ) * (Real.log (t / d : ℕ) - Real.log (t : ℝ) / 2)
  let g (d : ℕ) : ℝ := if t / d < d then f d else 0
  have hsum : (∑ d ∈ t.divisors, f d) = Λ t := by
    have ht1 : t ≠ 1 := by
      intro h
      simp [h] at hodd
    have hzero : (∑ d ∈ t.divisors, (μ d : ℝ)) = 0 := by
      rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
      simp [ht1]
    have hlog : (∑ d ∈ t.divisors, (μ d : ℝ) * Real.log (t / d : ℕ)) = Λ t := by
      simp only [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply,
        ArithmeticFunction.log_apply, ArithmeticFunction.intCoe_apply]
      exact (Nat.sum_divisorsAntidiagonal fun i j => (μ i : ℝ) * Real.log (j : ℝ)).symm
    simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, hlog,
      zero_mul, sub_zero]
  change 2 * (∑ d ∈ t.divisors, g d) = Λ t
  calc
    _ = (∑ d ∈ t.divisors, g (t / d)) + ∑ d ∈ t.divisors, g d := by
      rw [Nat.sum_div_divisors, two_mul]
    _ = _ := ?_
  rw [← Finset.sum_add_distrib, ← hsum]
  apply Finset.sum_congr rfl
  intro d hd
  let k := t / d
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  obtain ⟨hdt, ht0⟩ := Nat.mem_divisors.mp hd
  have hk0 : 0 < k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hdt) hd0
  have heq : d * k = t := Nat.mul_div_cancel' hdt
  have hkdiv : t / k = d := by simpa only [heq] using Nat.mul_div_cancel d hk0
  have hsq : Squarefree (d * k) := by simpa only [heq] using ht
  have hmu : (μ k : ℝ) = -(μ d : ℝ) := by
    have hmul : μ d * μ k = -1 := by
      rw [← isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hsq),
        heq, hodd]
    have hsqd : μ d * μ d = 1 := by
      simpa [pow_two] using moebius_sq_eq_one_of_squarefree
        (hsq.squarefree_of_dvd (dvd_mul_right d k))
    exact_mod_cast (show μ k = -μ d by
      calc
        μ k = (μ d * μ d) * μ k := by rw [hsqd, one_mul]
        _ = μ d * (μ d * μ k) := by rw [mul_assoc]
        _ = -μ d := by rw [hmul, mul_neg, mul_one])
  have hlogs : Real.log (t : ℝ) = Real.log (d : ℝ) + Real.log (k : ℝ) := by
    calc
      _ = Real.log ((d : ℝ) * k) := by exact congrArg Real.log (by exact_mod_cast heq.symm)
      _ = _ := Real.log_mul (by exact_mod_cast hd0.ne') (by exact_mod_cast hk0.ne')
  have hf : f k = f d := by
    change (μ k : ℝ) * (Real.log (t / k : ℕ) - Real.log (t : ℝ) / 2) =
      (μ d : ℝ) * (Real.log (k : ℝ) - Real.log (t : ℝ) / 2)
    rw [hkdiv, hmu, hlogs]
    ring
  change g k + g d = f d
  unfold g
  rw [hkdiv, hf]
  change (if d < k then f d else 0) + (if k < d then f d else 0) = f d
  rcases lt_trichotomy d k with hlt | he | hgt
  · simp [hlt, not_lt_of_gt hlt]
  · have hf0 : f d = 0 := by
      change (μ d : ℝ) * (Real.log (k : ℝ) - Real.log (t : ℝ) / 2) = 0
      rw [hlogs, he]
      ring
    simp [hf0]
  · simp [hgt, not_lt_of_gt hgt]

/-- The unweighted half-divisor sum vanishes for a nontrivial squarefree
integer with an even number of prime factors. -/
theorem even_squarefree_half_moebius_eq_zero {t : ℕ} (ht : Squarefree t)
    (ht1 : t ≠ 1) (heven : μ t = 1) :
    (∑ d ∈ t.divisors, if d < t / d then μ d else 0) = 0 := by
  let g (d : ℕ) : ℤ := if d < t / d then μ d else 0
  have hzero : (∑ d ∈ t.divisors, μ d) = 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta]
    simp [ht1]
  have hsum : (∑ d ∈ t.divisors, (g (t / d) + g d)) = (∑ d ∈ t.divisors, μ d) := by
    apply Finset.sum_congr rfl
    intro d hd
    let k := t / d
    obtain ⟨hdt, ht0⟩ := Nat.mem_divisors.mp hd
    have hk0 : 0 < k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hdt)
      (Nat.pos_of_mem_divisors hd)
    have heq : d * k = t := Nat.mul_div_cancel' hdt
    have hkdiv : t / k = d := by simpa only [heq] using Nat.mul_div_cancel d hk0
    have hsq : Squarefree (d * k) := by simpa only [heq] using ht
    have hcop := Nat.coprime_of_squarefree_mul hsq
    have hmu : μ k = μ d := by
      have hmul : μ d * μ k = 1 := by
        rw [← isMultiplicative_moebius.map_mul_of_coprime hcop, heq, heven]
      have hsqd : μ d * μ d = 1 := by
        simpa [pow_two] using moebius_sq_eq_one_of_squarefree
          (hsq.squarefree_of_dvd (dvd_mul_right d k))
      calc
        μ k = (μ d * μ d) * μ k := by rw [hsqd, one_mul]
        _ = μ d * (μ d * μ k) := by rw [mul_assoc]
        _ = μ d := by rw [hmul, mul_one]
    change g k + g d = μ d
    unfold g
    rw [hkdiv, hmu]
    change (if k < d then μ d else 0) + (if d < k then μ d else 0) = μ d
    have hne : d ≠ k := by
      intro h
      have hd1 : d = 1 := by simpa [← h] using hcop
      apply ht1
      simpa [← h, hd1] using heq.symm
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, not_lt_of_gt h]
    · simp [h, not_lt_of_gt h]
  have htwo : (∑ d ∈ t.divisors, g d) + (∑ d ∈ t.divisors, g d) = 0 := calc
    _ = (∑ d ∈ t.divisors, g (t / d)) + (∑ d ∈ t.divisors, g d) := by
      rw [Nat.sum_div_divisors t g]
    _ = 0 := by rw [← Finset.sum_add_distrib, hsum, hzero]
  change (∑ d ∈ t.divisors, g d) = 0
  omega

/-- On the upper side of the divisor midpoint a prime larger than the
cutoff leaves the negative of the whole Möbius divisor sum of its cofactor. -/
theorem upper_moebius_of_large_prime {s m B : ℕ} (hs : s.Prime)
    (hm : 0 < m) (hmB : m ≤ B) (hBs : B < s) :
    (∑ d ∈ (s * m).divisors, (μ d : ℝ) * (if B < d then 1 else 0)) =
      -(if m = 1 then 1 else 0) := by
  have hsm : ¬ s ∣ m := fun h => (not_le_of_gt hBs) ((Nat.le_of_dvd hm h).trans hmB)
  have hsum : (∑ d ∈ m.divisors, (μ d : ℝ)) = if m = 1 then 1 else 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
    by_cases h : m = 1 <;> simp [h]
  rw [moebius_divisor_pairing hs hsm, ← hsum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hdm := (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1).trans hmB
  have hsd : s ≤ s * d := by
    simpa using Nat.mul_le_mul_left s (Nat.pos_of_mem_divisors hd)
  simp [not_lt_of_ge hdm, hBs.trans_le hsd]

/-- A rough cofactor and a marked prime just below the midpoint give
the exact upper Möbius coefficient `1 + μ m`. -/
theorem upper_moebius_near_midpoint_prime {p m r : ℕ}
    (hp : p.Prime) (hpm : ¬ p ∣ m) (hmp : p < m)
    (hr : ∀ d ∈ m.divisors, d ≠ 1 → r ≤ d) (hsize : m < p * (r * r)) :
    (∑ d ∈ (p * m).divisors, (μ d : ℝ) * (if p * m < d * d then 1 else 0)) =
      1 + (μ m : ℝ) := by
  have hm : 0 < m := hp.pos.trans hmp
  have hm1 : m ≠ 1 := (hp.one_lt.trans hmp).ne'
  have hmzero : (∑ d ∈ m.divisors, (μ d : ℝ)) = 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
    simp [hm1]
  rw [moebius_divisor_pairing hp hpm]
  have hsum :
      (∑ d ∈ m.divisors, (μ d : ℝ) *
        ((if p * m < d * d then 1 else 0) - (if p * m < (p * d) * (p * d) then 1 else 0))) =
      ∑ d ∈ m.divisors, (-(μ d : ℝ) + (if d = 1 then (μ d : ℝ) else 0) +
        (if d = m then (μ d : ℝ) else 0)) := by
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h1 : d = 1
    · subst d
      have hpp : p * p < p * m := Nat.mul_lt_mul_of_pos_left hmp hp.pos
      have hprod : 1 ≤ p * m := Nat.succ_le_of_lt (Nat.mul_pos hp.pos hm)
      simp [not_lt_of_ge hprod, not_lt_of_gt hpp, hm1.symm]
    by_cases hdm : d = m
    · subst d
      have hmul : p * m < m * m := Nat.mul_lt_mul_of_pos_right hmp hm
      have hprod : p * m < (p * m) * (p * m) := by
        have h1pm : 1 < p * m := hp.one_lt.trans_le
          (by simpa using Nat.mul_le_mul_left p (Nat.succ_le_of_lt hm))
        simpa using Nat.mul_lt_mul_of_pos_left h1pm (Nat.mul_pos hp.pos hm)
      simp [hm1, hmul, hprod]
    let k := m / d
    have hd0 := Nat.pos_of_mem_divisors hd
    have hdk : d * k = m := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    have hk0 : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro hk
      exact hm.ne' (by simpa [hk] using hdk.symm)
    have hk1 : k ≠ 1 := by
      intro h
      exact hdm (by simpa [h] using hdk)
    have hkm : k ∈ m.divisors := Nat.mem_divisors.mpr
      ⟨⟨d, by rw [mul_comm, hdk]⟩, hm.ne'⟩
    have hbelow : d * d < p * m := by
      have hk := hr k hkm hk1
      have hkbound : d * k < (p * k) * k := by
        rw [hdk, mul_assoc]
        exact hsize.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hk))
      have hdlt := (Nat.mul_lt_mul_right hk0).mp hkbound
      calc
        d * d < d * (p * k) := Nat.mul_lt_mul_of_pos_left hdlt hd0
        _ = p * m := by rw [Nat.mul_left_comm, hdk]
    have habove : p * m < (p * d) * (p * d) := by
      have hd' := hr d hd h1
      have h := hsize.trans_le (Nat.mul_le_mul_left p (Nat.mul_le_mul hd' hd'))
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_lt_mul_of_pos_left h hp.pos
    simp [h1, hdm, not_lt_of_gt hbelow, habove]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, hmzero]
  simp [Nat.mem_divisors, hm.ne']

/-- With a second marked prime `q`, the upper Möbius coefficient is
twice the indicator of an odd number of prime factors in `s`. -/
theorem upper_moebius_near_midpoint_two_primes {p q s r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hsq : Squarefree (p * (q * s)))
    (hlarge : p < q * s) (hrough : ∀ d ∈ (q * s).divisors, d ≠ 1 → r ≤ d)
    (hsize : q * s < p * (r * r)) :
    (∑ d ∈ (p * (q * s)).divisors,
        (μ d : ℝ) * (if p * (q * s) < d * d then 1 else 0)) =
      (if μ s = -1 then 2 else 0) := by
  have hqs := hsq.squarefree_of_dvd (dvd_mul_left (q * s) p)
  have hs := hqs.squarefree_of_dvd (dvd_mul_left s q)
  have hpqs : ¬ p ∣ q * s := hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hsq)
  rw [upper_moebius_near_midpoint_prime hp hpqs hlarge hrough hsize,
    isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hqs),
    moebius_apply_prime hq]
  have hparity : μ s = -1 ∨ μ s = 1 := by
    have hprod : (μ s + 1) * (μ s - 1) = 0 := by
      nlinarith [moebius_sq_eq_one_of_squarefree hs]
    rcases mul_eq_zero.mp hprod with h | h <;> omega
  rcases hparity with h | h <;> norm_num [h]

/-- The midpoint sum on composites represents the prime indicator after
adding back the lower-divisor sum. This is the exact identity before any
Poisson or short-interval estimate. -/
theorem prime_indicator_eq_midpoint_moebius {t : ℕ} (ht : Squarefree t) (ht1 : t ≠ 1) :
    (if t.Prime then 1 else 0 : ℤ) =
      (if t.Prime then 0 else ∑ d ∈ t.divisors, if t / d < d then μ d else 0) +
      (∑ d ∈ t.divisors, if d < t / d then μ d else 0) := by
  by_cases hp : t.Prime
  · simp only [hp, if_true, zero_add]
    rw [hp.divisors, Finset.sum_insert (by simpa using hp.ne_one.symm), Finset.sum_singleton]
    simp [hp.one_lt, Nat.div_self hp.pos, not_lt_of_ge hp.one_lt.le]
  · simp only [hp, if_false]
    have ht0 : (∑ d ∈ t.divisors, μ d) = 0 := by
      rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta]
      simp [ht1]
    have hsplit : (∑ d ∈ t.divisors,
        ((if t / d < d then μ d else 0) + (if d < t / d then μ d else 0))) =
        (∑ d ∈ t.divisors, μ d) := by
      apply Finset.sum_congr rfl
      intro d hd
      have heq : d * (t / d) = t := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      have hne : d ≠ t / d := by
        intro h
        have hsq : Squarefree (d * (t / d)) := by simpa only [heq] using ht
        have hd1 : d = 1 := by simpa [← h] using Nat.coprime_of_squarefree_mul hsq
        apply ht1
        calc
          t = d * (t / d) := heq.symm
          _ = 1 := by rw [← h, hd1, one_mul]
      rcases lt_or_gt_of_ne hne with h | h
      · simp [h, not_lt_of_gt h]
      · simp [h, not_lt_of_gt h]
    rw [← Finset.sum_add_distrib, hsplit, ht0]

/-- On a squarefree integer the complementary divisor sign is obtained
by multiplying the original sign by the sign of the integer. -/
theorem moebius_complement_value {t d : ℕ} (ht : Squarefree t) (hd : d ∈ t.divisors) :
    μ (t / d) = μ t * μ d := by
  have heq : d * (t / d) = t := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have hsq : Squarefree (d * (t / d)) := by simpa only [heq] using ht
  have hmul : μ d * μ (t / d) = μ t := by
    rw [← isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hsq), heq]
  have hsqd : μ d * μ d = 1 := by
    simpa [pow_two] using moebius_sq_eq_one_of_squarefree
      (hsq.squarefree_of_dvd (dvd_mul_right d (t / d)))
  calc
    μ (t / d) = (μ d * μ d) * μ (t / d) := by rw [hsqd, one_mul]
    _ = μ t * μ d := by rw [mul_assoc, hmul, mul_comm]

/-- An upper divisor cutoff is a complementary short-cofactor cutoff,
with the Möbius sign of the original squarefree integer outside the sum. -/
theorem upper_moebius_eq_short_cofactor {t : ℕ} (ht : Squarefree t) (D : ℕ) :
    (∑ d ∈ t.divisors, if D < d then μ d else 0) =
      μ t * ∑ d ∈ t.divisors, if D < t / d then μ d else 0 := by
  calc
    _ = ∑ d ∈ t.divisors, if D < t / d then μ (t / d) else 0 :=
      (Nat.sum_div_divisors t (fun d => if D < d then μ d else 0)).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [moebius_complement_value ht hd]
      split <;> simp

end TypeII

/-- Truncating inclusion-exclusion at order `k` leaves an error bounded
by the number of subsets of size `k + 1`. -/
theorem truncated_inclusion_exclusion_error (r k : ℕ) :
    |(∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ j * r.choose j)) -
      (if r = 0 then 1 else 0)| ≤ (r.choose (k + 1) : ℤ) := by
  cases r with
  | zero =>
    simp [Finset.sum_range_succ', Nat.choose_zero_succ]
  | succ r =>
    rw [Int.alternating_sum_range_choose_eq_choose]
    simpa using (show (r.choose k : ℤ) ≤ ((r + 1).choose (k + 1) : ℤ) by
      exact_mod_cast (show r.choose k ≤ (r + 1).choose (k + 1) by
        rw [Nat.choose_succ_succ]
        omega))

/-- For a finite set of prime divisors, the first omitted sieve layer
provides the pointwise error count. -/
theorem truncated_prime_factor_sieve_error (t k z : ℕ) :
    let s := t.primeFactors.filter (· ≤ z)
    |(∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ j * s.card.choose j)) -
      (if s = ∅ then 1 else 0)| ≤ ((s.powersetCard (k + 1)).card : ℤ) := by
  simpa only [Finset.card_powersetCard, Finset.card_eq_zero] using
    truncated_inclusion_exclusion_error (t.primeFactors.filter (· ≤ z)).card k

/-- After weighting by the divisor count of a squarefree integer with
`w` prime factors, the sieve truncation error is at most `8^w / 2^k`.
The sieve may use any subset of its prime factors. -/
theorem weighted_sieve_truncation_moment {r w : ℕ} (hr : r ≤ w) (k : ℕ) :
    (2 : ℤ) ^ k * 2 ^ w *
      |(∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ j * r.choose j)) -
        (if r = 0 then 1 else 0)| ≤ 8 ^ w := by
  have herr := truncated_inclusion_exclusion_error r k
  by_cases hk : r < k + 1
  · rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero] at herr
    rw [le_antisymm herr (abs_nonneg _), mul_zero]
    positivity
  · have hk' : k ≤ w := by omega
    have hcount : (r.choose (k + 1) : ℤ) ≤ (2 : ℤ) ^ w := by
      exact_mod_cast (Nat.choose_le_two_pow r (k + 1)).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
    have hp : (2 : ℤ) ^ k ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hk'
    calc
      _ ≤ ((2 : ℤ) ^ w * 2 ^ w) * 2 ^ w :=
        mul_le_mul (mul_le_mul_of_nonneg_right hp (by positivity)) (herr.trans hcount)
          (abs_nonneg _) (by positivity)
      _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num

/-- Telescoping keeps every block after the current index exact. In
particular a failed exact sieve in the suffix kills this summand. -/
theorem ordered_sieve_block_difference (L : ℕ) (T E : ℕ → ℤ) :
    (∏ i ∈ range L, T i) - (∏ i ∈ range L, E i) =
      ∑ j ∈ range L, (T j - E j) *
        ∏ i ∈ (range L).erase j, (if i < j then T i else E i) := by
  let w (j i : ℕ) := if i < j then T i else E i
  let h (j : ℕ) := ∏ i ∈ range L, w j i
  have hL : h L = ∏ i ∈ range L, T i := by
    apply prod_congr rfl
    intro i hi
    simp [w, mem_range.mp hi]
  have h0 : h 0 = ∏ i ∈ range L, E i := by simp [h, w]
  rw [← hL, ← h0, ← sum_range_sub h L]
  apply sum_congr rfl
  intro j hj
  have hrest : (∏ i ∈ (range L).erase j, w (j + 1) i) =
      ∏ i ∈ (range L).erase j, w j i := by
    apply prod_congr rfl
    intro i hi
    have hij := (mem_erase.mp hi).1
    have hiff : i < j + 1 ↔ i < j := by omega
    simp only [w, hiff]
  change (∏ i ∈ range L, w (j + 1) i) - (∏ i ∈ range L, w j i) = _
  rw [← mul_prod_erase _ (w (j + 1)) hj, ← mul_prod_erase _ (w j) hj, hrest, ← sub_mul]
  simp [w]

/-- Amplifying the truncation error charges the amplification only to
the prime divisors in this block. The amplifier can be arbitrarily large. -/
theorem amplified_sieve_block_error (r k : ℕ) {a : ℤ} (ha : 1 ≤ a) :
    a ^ k * |(∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * r.choose j) -
      (if r = 0 then 1 else 0)| ≤ (a * 2) ^ r := by
  have herr := truncated_inclusion_exclusion_error r k
  by_cases h : r < k + 1
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero] at herr
    rw [le_antisymm herr (abs_nonneg _), mul_zero]
    exact pow_nonneg (by linarith) _
  · rw [mul_pow]
    apply mul_le_mul (pow_le_pow_right₀ ha (by omega : k ≤ r)) _ (abs_nonneg _) (pow_nonneg (by omega) _)
    exact herr.trans (by exact_mod_cast Nat.choose_le_two_pow r (k + 1))

/-- The high-degree tail in Boolean Möbius inversion.  A bounded test of
the set of small prime factors has coefficients bounded by `2 ^ u.card`. -/
theorem abs_subset_transform_tail {ι : Type*} (s : Finset ι) (k : ℕ)
    (c : Finset ι → ℝ) (hc : ∀ u ∈ s.powerset, |c u| ≤ 2 ^ u.card) :
    (2 : ℝ) ^ k * |∑ u ∈ s.powerset.filter (fun u => k < u.card), c u| ≤ 5 ^ s.card := by
  classical
  have hsum := Finset.prod_one_add (f := fun _ : ι => (4 : ℝ)) s
  norm_num only [Finset.prod_const] at hsum
  rw [hsum]
  calc
    _ ≤ (2 : ℝ) ^ k * ∑ u ∈ s.powerset.filter (fun u => k < u.card), |c u| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ∑ u ∈ s.powerset.filter (fun u => k < u.card), (4 : ℝ) ^ u.card := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨hus, hku⟩ := Finset.mem_filter.mp hu
      have hp : (2 : ℝ) ^ k ≤ 2 ^ u.card := pow_le_pow_right₀ (by norm_num) hku.le
      calc
        _ ≤ (2 : ℝ) ^ u.card * 2 ^ u.card :=
          mul_le_mul hp (hc u hus) (abs_nonneg _) (by positivity)
        _ = _ := by rw [← mul_pow]; norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)

/-- A rational lower bound for the log masses used in the prime-factor
regions. The first term of the odd log series already suffices. -/
theorem rational_log_ratio_lower {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2 * (b - a) / (b + a) ≤ Real.log (b / a) := by
  let x := (b - a) / (b + a)
  have hba : 0 < b + a := add_pos (ha.trans_le hab) ha
  have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hab) hba.le
  have hx1 : x < 1 := (div_lt_one hba).mpr (by linarith)
  have hratio : (1 + x) / (1 - x) = b / a := by
    dsimp [x]
    field_simp [ha.ne', hba.ne']
    ring
  have h := Real.sum_range_le_log_div hx0 hx1 1
  simp [hratio] at h
  rw [mul_div_assoc]
  change 2 * x ≤ Real.log (b / a)
  linarith

/-- Expand the gcd weight in the zero Poisson mode into restrictions to
multiples of divisors of the modulus. -/
theorem sum_gcd_weight_eq_totient_sum {a : ℕ} (ha : a ≠ 0)
    (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ s, w d * ((a.gcd d : ℕ) : ℝ)) =
    ∑ e ∈ a.divisors, (e.totient : ℝ) * ∑ d ∈ s.filter (e ∣ ·), w d := by
  have hdiv (d : ℕ) : (a.gcd d).divisors = a.divisors.filter (· ∣ d) := by
    ext e
    simp [Nat.mem_divisors, Nat.gcd_ne_zero_left ha, ha, Nat.dvd_gcd_iff]
  calc
    _ = ∑ d ∈ s, w d * (∑ e ∈ a.divisors.filter (· ∣ d), (e.totient : ℝ)) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← hdiv d, ← Nat.cast_sum, Nat.sum_totient]
    _ = ∑ d ∈ s, ∑ e ∈ a.divisors, if e ∣ d then w d * (e.totient : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      split <;> simp_all [mul_comm]

/-- A function of the gcd with the modulus expands into weights supported
on divisor multiples. This covers the zero mode for general periodic weights. -/
theorem sum_gcd_function_eq_moebius_sum {a : ℕ} (ha : a ≠ 0)
    (s : Finset ℕ) (w F : ℕ → ℝ) :
    (∑ d ∈ s, w d * F (a.gcd d)) =
      ∑ e ∈ a.divisors,
        (∑ p ∈ e.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℝ) * F p.2) *
          ∑ d ∈ s.filter (e ∣ ·), w d := by
  let f (e : ℕ) : ℝ :=
    ∑ p ∈ e.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℝ) * F p.2
  have hInv : ∀ e > 0, (∑ p ∈ e.divisors, f p) = F e :=
    ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr fun _ _ => rfl
  have hdiv (d : ℕ) : (a.gcd d).divisors = a.divisors.filter (· ∣ d) := by
    ext e
    simp [Nat.mem_divisors, Nat.gcd_ne_zero_left ha, ha, Nat.dvd_gcd_iff]
  change (∑ d ∈ s, w d * F (a.gcd d)) =
    ∑ e ∈ a.divisors, f e * ∑ d ∈ s.filter (e ∣ ·), w d
  calc
    _ = ∑ d ∈ s, w d * (∑ e ∈ a.divisors.filter (· ∣ d), f e) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← hdiv d, hInv _ (Nat.gcd_pos_of_pos_left d (Nat.pos_of_ne_zero ha))]
    _ = ∑ d ∈ s, ∑ e ∈ a.divisors, if e ∣ d then w d * f e else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      split <;> simp_all [mul_comm]

/-- Multiplication modulo `m` visits every multiple of `gcd m d` with the
same multiplicity. This is the finite average in the periodic zero mode. -/
theorem sum_mul_mod_eq_gcd_sum {m : ℕ} (hm : 0 < m) (d : ℕ) (W : ℕ → ℝ) :
    let g := m.gcd d
    (∑ k ∈ Finset.range m, W ((d * k) % m)) =
      (g : ℝ) * ∑ j ∈ Finset.range (m / g), W (g * j) := by
  let g := m.gcd d
  let c := m / g
  let a := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hm
  have hmc : g * c = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m d)
  have hda : g * a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right m d)
  have hc : 0 < c := Nat.pos_of_ne_zero (fun hc0 =>
    hm.ne' (by simpa only [hc0, mul_zero] using hmc.symm))
  have hcop : c.Coprime a := Nat.coprime_div_gcd_div_gcd hg
  let f (k : ℕ) : ℕ := (a * k) % c
  have hinj : Set.InjOn f (Finset.range c : Set ℕ) := by
    intro i hi j hj hij
    exact (Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one hij).eq_of_lt_of_lt
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  have himage : (Finset.range c).image f = Finset.range c := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.mod_lt _ hc)
    · exact (Finset.card_image_of_injOn hinj).ge
  have hperm : (∑ k ∈ Finset.range c, W (g * f k)) = ∑ j ∈ Finset.range c, W (g * j) := by
    calc
      _ = ∑ j ∈ (Finset.range c).image f, W (g * j) := (Finset.sum_image hinj).symm
      _ = _ := by rw [himage]
  have hrepeat (v : ℕ) : (∑ k ∈ Finset.range (v * c), W (g * f k)) =
      (v : ℝ) * ∑ k ∈ Finset.range c, W (g * f k) := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      have hmod : f (v * c + k) = f k := by
        change (a * (v * c + k)) % c = (a * k) % c
        rw [mul_add, ← mul_assoc, mul_comm (a * v) c, Nat.mul_add_mod]
      rw [hmod]
  have hmod (k : ℕ) : (d * k) % m = g * f k := by
    change (d * k) % m = g * ((a * k) % c)
    rw [← hda, ← hmc, mul_assoc, Nat.mul_mod_mul_left]
  change (∑ k ∈ Finset.range m, W ((d * k) % m)) =
    (g : ℝ) * ∑ j ∈ Finset.range c, W (g * j)
  simp_rw [hmod, ← hmc]
  rw [hrepeat, hperm]

/-- Uniform control against all bounded signs controls the total residue
discrepancy. The sign test may depend on the discrepancy itself. -/
theorem sum_abs_residue_error_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {A : ℝ}
    (h : ∀ g : ι → ℝ, (∀ i ∈ s, |g i| ≤ 1) → |∑ i ∈ s, g i * f i| ≤ A) :
    ∑ i ∈ s, |f i| ≤ A := by
  let sign (i : ι) : ℝ := if 0 ≤ f i then 1 else -1
  have hsign : ∀ i ∈ s, |sign i| ≤ 1 := by
    intro i _
    dsimp [sign]
    split <;> norm_num
  have hsum : (∑ i ∈ s, sign i * f i) = ∑ i ∈ s, |f i| := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ f i
    · simp [sign, hi, abs_of_nonneg hi]
    · simp [sign, hi, abs_of_neg (lt_of_not_ge hi)]
  have hb := h sign hsign
  rw [hsum, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hb
  exact hb

/-- A moment with base `a` bounds the absolute mass beyond the factor-count
cutoff `k`, provided the summand is bounded by a nonnegative weight times
`2 ^ count`. The input summand may already include a bounded test weight. -/
theorem abs_factor_count_tail_le {ι : Type*} (s : Finset ι)
    (count : ι → ℕ) (f w : ι → ℝ) (k : ℕ) {a : ℝ} (ha : 2 ≤ a)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, |f i| ≤ w i * 2 ^ count i) :
    (∑ i ∈ s.filter (fun i => k ≤ count i), |f i|) ≤
      (2 / a) ^ k * ∑ i ∈ s, w i * a ^ count i := by
  have ha0 : 0 < a := by linarith
  have hk : 0 < a ^ k := pow_pos ha0 _
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hk, Finset.sum_mul, Finset.mul_sum]
  calc
    ∑ i ∈ s.filter (fun i => k ≤ count i), |f i| * a ^ k ≤
        ∑ i ∈ s.filter (fun i => k ≤ count i), 2 ^ k * (w i * a ^ count i) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨his, hik⟩ := Finset.mem_filter.mp hi
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hik
      have hp : (2 : ℝ) ^ j ≤ a ^ j := pow_le_pow_left₀ (by norm_num) ha _
      calc
        |f i| * a ^ k ≤ (w i * 2 ^ count i) * a ^ k :=
          mul_le_mul_of_nonneg_right (hf i his) hk.le
        _ ≤ 2 ^ k * (w i * a ^ count i) := by
          rw [hj, pow_add, pow_add]
          have hweight : 0 ≤ w i * 2 ^ k * a ^ k :=
            mul_nonneg (mul_nonneg (hw i his) (by positivity)) hk.le
          calc
            _ = (w i * 2 ^ k * a ^ k) * 2 ^ j := by ring
            _ ≤ (w i * 2 ^ k * a ^ k) * a ^ j := mul_le_mul_of_nonneg_left hp hweight
            _ = _ := by ring
    _ ≤ ∑ i ∈ s, 2 ^ k * (w i * a ^ count i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i hi _
      positivity [hw i hi]

/-- Replacing logarithmic weights by their value at the left endpoint
costs at most the relative interval width times the absolute coefficient mass. -/
theorem abs_log_weight_replacement_le {ι : Type*} (s : Finset ι) (t c : ι → ℝ)
    {x H : ℝ} (hx : 0 < x) (ht : ∀ i ∈ s, x ≤ t i ∧ t i ≤ x + H) :
    |(∑ i ∈ s, c i * Real.log (t i)) - Real.log x * ∑ i ∈ s, c i| ≤
      (H / x) * ∑ i ∈ s, |c i| := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  obtain ⟨hlo, hhi⟩ := ht i hi
  have hti := hx.trans_le hlo
  have hlog : 0 ≤ Real.log (t i) - Real.log x :=
    sub_nonneg.mpr (Real.log_le_log hx hlo)
  have hbound : Real.log (t i) - Real.log x ≤ H / x := by
    rw [← Real.log_div hti.ne' hx.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hti hx)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hx]
    nlinarith [div_mul_cancel₀ H hx.ne']
  rw [mul_comm (Real.log x), ← mul_sub, abs_mul, abs_of_nonneg hlog, mul_comm (H / x)]
  exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)

/-- Bound the density integrand for balanced prime triples with all exponents
at least one fifth, taking `c` to be a largest exponent. -/
theorem balanced_triple_product_ge {a b c : ℝ} (ha : 1 / 5 ≤ a) (hb : 1 / 5 ≤ b)
    (hc : 1 / 3 ≤ c) (hc' : c ≤ 1 / 2) (hsum : a + b + c = 1) :
    3 / 100 ≤ a * b * c := by
  have hab : (a + b) / 5 - 1 / 25 ≤ a * b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hs : (a + b) / 5 - 1 / 25 = (4 / 5 - c) / 5 := by linarith
  have hcurve : 3 / 100 ≤ (4 / 5 - c) / 5 * c := by
    have h1 : 0 ≤ c - 3 / 10 := by linarith
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr hc')]
  rw [hs] at hab
  exact hcurve.trans (mul_le_mul_of_nonneg_right hab (by linarith))

/-- A fixed Poisson mode can be near a nonzero modulation only on a short
interval of divisors. Here `r` is the mode number divided by the modulus. -/
theorem poisson_mode_support_diameter {r β δ Y d₁ d₂ : ℝ}
    (hβ : 0 < β) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hY₁ : d₁ ≤ 2 * Y) (hY₂ : d₂ ≤ 2 * Y)
    (h₁ : |r / d₁ - β| ≤ δ) (h₂ : |r / d₂ - β| ≤ δ) :
    d₂ - d₁ ≤ 4 * Y * δ / β := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h₁
  have hup : r ≤ (β + δ) * d₁ :=
    (div_le_iff₀ hd₁).mp (by linarith [(abs_le.mp h₁).2])
  have hlo : (β - δ) * d₂ ≤ r :=
    (le_div_iff₀ hd₂).mp (by linarith [(abs_le.mp h₂).1])
  rw [le_div_iff₀ hβ]
  have hwidth : δ * (d₁ + d₂) ≤ δ * (4 * Y) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ
  nlinarith [hlo.trans hup]

/-- The increase in the number of Poisson modes is compensated by the
decrease in their divisor support. -/
theorem poisson_mode_count_mul_width_le {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) :
    (β + δ) * min 1 (δ / β) ≤ 2 * δ := by
  by_cases h : β ≤ δ
  · rw [min_eq_left ((le_div_iff₀ hβ).mpr (by simpa using h)), mul_one]
    linarith
  · rw [min_eq_right ((div_le_iff₀ hβ).mpr (by simpa using le_of_lt (lt_of_not_ge h)))]
    calc
      (β + δ) * (δ / β) ≤ (2 * β) * (δ / β) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ hβ.le)
      _ = 2 * δ := by field_simp

/-- A finite geometric sum approximates the reciprocal phase on a divisor segment. -/
theorem reciprocal_polynomial_error (k : ℕ) {d s : ℝ} (hd : 0 < d)
    (hs : |s| ≤ d / 2) :
    |1 / (d + s) - (∑ j ∈ Finset.range k, (-s / d) ^ j) / d| ≤
      2 / d * (|s| / d) ^ k := by
  have hhalf : d / 2 ≤ d + s := by linarith [(abs_le.mp hs).1]
  have hpos : 0 < d + s := by linarith
  have hscale : 1 - -s / d = (d + s) / d := by
    field_simp [hd.ne']
    ring
  have hidentity :
      1 / (d + s) - (∑ j ∈ Finset.range k, (-s / d) ^ j) / d =
        (-s / d) ^ k / (d + s) := by
    apply (mul_right_cancel₀ hpos.ne')
    rw [sub_mul, div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne', div_mul_eq_mul_div,
      mul_div_assoc, ← hscale, geom_sum_mul_neg]
    ring
  rw [hidentity, abs_div, abs_pow, abs_div, abs_neg, abs_of_pos hd, abs_of_pos hpos]
  calc
    _ ≤ (|s| / d) ^ k / (d / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
    _ = _ := by ring

/-- Padding each resonant interval to a common minimum length costs at most
one such length per mode. The total unpadded length is bounded separately. -/
theorem poisson_padded_support_bound {β δ Y L : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hY : 0 ≤ Y) :
    (β + δ) * (Y * min 1 (δ / β) + L) ≤ 2 * δ * Y + (β + δ) * L := by
  rw [mul_add, mul_comm Y, ← mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (poisson_mode_count_mul_width_le hβ hδ) hY) _

/-- The contributions from paired subsets cancel in the limit where the
marked prime exponent vanishes. Only the boundary binomial layer survives. -/
theorem weighted_midpoint_layer_cancel (m k : ℕ) (w : ℕ → ℝ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) * w j) -
      (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (m.choose j : ℝ) * w j) =
      (-1 : ℝ) ^ k * (m.choose k : ℝ) * w k := by
  rw [Finset.sum_range_succ]
  ring

/-- The semiprime and five-factor boundary coefficients cannot both be
larger than minus six sevenths, for any endpoint value of the weight. -/
theorem midpoint_weight_negative_boundary (w : ℝ) :
    min (w - 1) (-6 * w) ≤ -(6 / 7 : ℝ) := by
  by_cases h : w ≤ 1 / 7
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith [le_of_lt (lt_of_not_ge h)])

/-- For a five-factor number with all pairs below the midpoint and all
triples above it, a small marked exponent controls the error from the
limiting negative boundary coefficient. -/
theorem five_factor_midpoint_weight_le (w : ℝ → ℝ) {L a b c d s : ℝ}
    (hw : ∀ x y : ℝ, |w x - w y| ≤ L * |x - y|) (hw0 : w 0 = 1)
    (hs : 0 ≤ s) (htotal : a + b + c + d + s = 1)
    (hab : a + b ≤ 1 / 2) (hac : a + c ≤ 1 / 2) (had : a + d ≤ 1 / 2)
    (hbc : b + c ≤ 1 / 2) (hbd : b + d ≤ 1 / 2) (hcd : c + d ≤ 1 / 2) :
    w s - 1 + (w a - w (s + a)) + (w b - w (s + b)) +
        (w c - w (s + c)) + (w d - w (s + d)) -
        (w (a + b) + w (a + c) + w (a + d) + w (b + c) + w (b + d) + w (c + d)) ≤
      -6 * w (1 / 2) + 8 * L * s := by
  have hwmark : w s - 1 ≤ L * s := by
    simpa [hw0, abs_of_nonneg hs] using (abs_le.mp (hw s 0)).2
  have hshift (x : ℝ) : w x - w (s + x) ≤ L * s := by
    have hx : x - (s + x) = -s := by ring
    simpa [hx, abs_of_nonneg hs] using (abs_le.mp (hw x (s + x))).2
  have hpair (x : ℝ) (hx : x ≤ 1 / 2) :
      w (1 / 2) - w x ≤ L * (1 / 2 - x) := by
    have h := (abs_le.mp (hw (1 / 2) x)).2
    rw [abs_of_nonneg (sub_nonneg.mpr hx)] at h
    exact h
  have hwidth :
      (1 / 2 - (a + b)) + (1 / 2 - (a + c)) + (1 / 2 - (a + d)) +
        (1 / 2 - (b + c)) + (1 / 2 - (b + d)) + (1 / 2 - (c + d)) = 3 * s := by
    linarith
  nlinarith [hshift a, hshift b, hshift c, hshift d, hpair _ hab, hpair _ hac,
    hpair _ had, hpair _ hbc, hpair _ hbd, hpair _ hcd, congrArg (L * ·) hwidth]

/-- The periodized Poisson amplitude on real Heisenberg coordinates. -/
noncomputable def poissonHeisenberg (W : ℝ → ℂ) (c p q r : ℝ) : ℂ :=
  ∑' j : ℤ, W (c * (j - q)) *
    Complex.exp (((r - j * p : ℝ) : ℂ) * (2 * Real.pi * Complex.I))

/-- Right multiplication by an integer Heisenberg element preserves the
periodized Poisson amplitude. -/
theorem poissonHeisenberg_lattice_invariant (W : ℝ → ℂ) (c p q r : ℝ)
    (a b h : ℤ) :
    poissonHeisenberg W c (p + a) (q + b) (r + h + p * b) =
      poissonHeisenberg W c p q r := by
  unfold poissonHeisenberg
  rw [← Equiv.tsum_eq (Equiv.addRight b)]
  apply tsum_congr
  intro j
  change W (c * ((↑(j + b) : ℝ) - (q + b))) *
      Complex.exp (((r + h + p * b - ↑(j + b) * (p + a) : ℝ) : ℂ) *
        (2 * Real.pi * Complex.I)) = _
  have harg : ((↑(j + b) : ℝ) - (q + b)) = (j : ℝ) - q := by push_cast; ring
  have hphase :
      r + h + p * b - (↑(j + b) : ℝ) * (p + a) =
        r - j * p + (↑(h - (j + b) * a) : ℝ) := by push_cast; ring
  rw [harg, hphase, Complex.ofReal_add, add_mul, Complex.exp_add,
    Complex.ofReal_intCast, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Along the right-invariant horizontal direction the phase variation
depends on the shifted mode index `j - q`. -/
theorem poisson_horizontal_phase_sub_le (p q r s j : ℝ) :
    ‖Complex.exp (((r + s * q - j * (p + s) : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) -
      Complex.exp (((r - j * p : ℝ) : ℂ) * (2 * Real.pi * Complex.I))‖ ≤
    2 * Real.pi * (|s| * |q - j|) := by
  have hcast (a : ℝ) : (a : ℂ) * (2 * Real.pi * Complex.I) =
      Complex.I * (↑(2 * Real.pi * a) : ℂ) := by push_cast; ring
  have hphase : r + s * q - j * (p + s) = (r - j * p) + s * (q - j) := by ring
  rw [hphase, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_sub_one]
  rw [norm_mul, hcast (r - j * p), Complex.norm_exp_I_mul_ofReal, one_mul]
  rw [hcast (s * (q - j))]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul s, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

/-- For the uniform logarithmic cutoff of half-width 1/10, pairing
complementary divisors gives this clipped linear function. -/
noncomputable def tripleClip (d : ℝ) : ℝ := max (-1) (min 1 (10 * d))

private theorem tripleClip_pos_side {d : ℝ} (hd : 0 ≤ d) :
    tripleClip d = min 1 (10 * d) := by
  unfold tripleClip
  exact max_eq_right (le_min (by norm_num) (by linarith))

/-- On balanced triples, the averaged divisor coefficient dominates
8/3 times the calibrated cubic coefficient. Inputs are sorted. -/
theorem balanced_triple_clip_lower {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1)
    (hs : a + b + c = 2) :
    4 * a * b * c ≤ tripleClip (1-a) + tripleClip (1-b) + tripleClip (1-c) - 1 := by
  rw [tripleClip_pos_side (by linarith : 0 ≤ 1-a),
    tripleClip_pos_side (by linarith : 0 ≤ 1-b),
    tripleClip_pos_side (by linarith : 0 ≤ 1-c), min_eq_left (by linarith : 1 ≤ 10*(1-a))]
  have hc0 : 0 ≤ c := by linarith
  have hprod : 4*a*b*c ≤ (2-c)^2*c := by
    rw [show 2-c = a+b by linarith]
    nlinarith [mul_nonneg (sq_nonneg (a-b)) hc0]
  have hlin : (2-c)^2*c ≤ 1+(1-c) := by
    nlinarith [mul_nonneg (sq_nonneg (1-c)) (show 0 ≤ 2-c by linarith)]
  by_cases hb : 1 ≤ 10*(1-b)
  · rw [min_eq_left hb]
    have hmin : 1-c ≤ min 1 (10*(1-c)) := le_min (by linarith) (by linarith)
    linarith
  · rw [min_eq_right (by linarith : 10*(1-b) ≤ 1),
      min_eq_right (by linarith : 10*(1-c) ≤ 1)]
    have hbw : b*c ≤ 1 := mul_le_one₀ (by linarith) (by linarith) hc
    nlinarith [mul_le_mul_of_nonneg_left hbw ha]

/-- An unbalanced triple has nonnegative coefficient. It vanishes when
the largest normalized prime logarithm reaches 11/10. -/
theorem unbalanced_triple_clip {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 1 ≤ c) (hs : a + b + c = 2) :
    0 ≤ tripleClip (1-a) + tripleClip (1-b) + tripleClip (1-c) - 1 ∧
    (11/10 ≤ c → tripleClip (1-a) + tripleClip (1-b) + tripleClip (1-c) - 1 = 0) := by
  rw [tripleClip_pos_side (by linarith : 0 ≤ 1-a),
    tripleClip_pos_side (by linarith : 0 ≤ 1-b),
    min_eq_left (by linarith : 1 ≤ 10*(1-a))]
  unfold tripleClip
  rw [min_eq_right (by linarith : 10*(1-c) ≤ 1)]
  constructor
  · have h := min_le_min_left (1 : ℝ) (show 10*(c-1) ≤ 10*(1-b) by linarith)
    rcases le_total (10*(c-1)) 1 with he | he
    · rw [min_eq_right he] at h
      linarith [le_max_right (-1 : ℝ) (10*(1-c))]
    · rw [min_eq_left he] at h
      linarith [le_max_left (-1 : ℝ) (10*(1-c))]
  · intro he
    rw [min_eq_left (by linarith : 1 ≤ 10*(1-b)),
      max_eq_left (by linarith : 10*(1-c) ≤ -1)]
    norm_num

/-- The uniform cutoff has constant coefficient two on the inner
triangle. The factor 9/2 is sharp at the equal-exponent point. -/
theorem inner_triple_clip_lower {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 9/10)
    (hs : a + b + c = 2) :
    (9/2 : ℝ) * (3/2 * a*b*c) ≤
      tripleClip (1-a) + tripleClip (1-b) + tripleClip (1-c) - 1 := by
  have hone (x : ℝ) (hx : x ≤ 9/10) : tripleClip (1-x) = 1 := by
    unfold tripleClip
    rw [min_eq_left (by linarith : 1 ≤ 10*(1-x))]
    norm_num
  rw [hone a (by linarith), hone b (by linarith), hone c hc]
  have hprod : 4*a*b*c ≤ (2-c)^2*c := by
    rw [show 2-c = a+b by linarith]
    nlinarith [mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ c by linarith)]
  have hmax : (2-c)^2*c ≤ 32/27 := by
    nlinarith [mul_nonneg (sq_nonneg (c-2/3)) (show 0 ≤ 8/3-c by linarith)]
  linarith

/-- Pairing singleton and complementary pair terms for a symmetric
tail function when the normalized prime logarithms sum to two. -/
theorem symmetric_triple_cutoff (G : ℝ → ℝ)
    (hG : ∀ x, 2 * G x = 1 + tripleClip (1-x))
    (hsym : ∀ x, G (2-x) = 1 - G x)
    {a b c : ℝ} (hs : a + b + c = 2) :
    -1 + G a + G b + G c - G (a+b) - G (b+c) - G (a+c) =
      tripleClip (1-a) + tripleClip (1-b) + tripleClip (1-c) - 1 := by
  rw [show a+b = 2-c by linarith, show b+c = 2-a by linarith,
    show a+c = 2-b by linarith, hsym c, hsym a, hsym b]
  linarith [hG a, hG b, hG c]

/-- A symmetric mixture of centered uniform profiles of half-width at
most 1/10 retains the balanced bounds and the unbalanced sign. -/
theorem concentrated_triple_profile (f : ℝ → ℝ) (hm : Monotone f)
    (ho : ∀ x, f (-x) = -f x) (hu : ∀ x, 1/10 ≤ x → f x = 1)
    (hd : ∀ x, 0 ≤ x → tripleClip x ≤ f x)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hs : a + b + c = 2) :
    let v := f (1-a) + f (1-b) + f (1-c) - 1
    0 ≤ v ∧ (c ≤ 1 → 4*a*b*c ≤ v) ∧
    (c ≤ 9/10 → 27/4*a*b*c ≤ v) ∧ (11/10 ≤ c → v = 0) := by
  dsimp only
  have hdom (hc : c ≤ 1) :
      tripleClip (1-a) + tripleClip (1-b) + tripleClip (1-c) - 1 ≤
        f (1-a) + f (1-b) + f (1-c) - 1 := by
    linarith [hd (1-a) (by linarith), hd (1-b) (by linarith), hd (1-c) (by linarith)]
  have hbal (hc : c ≤ 1) := (balanced_triple_clip_lower ha hab hbc hc hs).trans (hdom hc)
  have hleft := hu (1-a) (by linarith)
  have hright : f (1-c) = -f (c-1) := by rw [← ho, neg_sub]
  refine ⟨?_, hbal, ?_, ?_⟩
  · rcases le_total c 1 with hc | hc
    · have hb : 0 ≤ b := by linarith
      have hc' : 0 ≤ c := by linarith
      exact le_trans (by positivity) (hbal hc)
    · linarith [hm (show c-1 ≤ 1-b by linarith)]
  · intro hc
    linarith [inner_triple_clip_lower hab hbc hc hs, hdom (by linarith)]
  · intro hc
    rw [hleft, hright, hu (1-b) (by linarith), hu (c-1) (by linarith)]
    norm_num

/-- A sufficient set of local budgets for the symmetric divisor cutoff.
The higher odd layers enter through their signed sum. -/
theorem triple_clip_local_budget {n balanced inner triples higher err target : ℝ}
    (hb : n / 5 ≤ balanced) (hi : 2 * n / 25 ≤ inner)
    (ht : 8/3 * balanced + 11/6 * inner ≤ triples)
    (hh : -(13/20) * n ≤ higher) (he : |err| ≤ n / 100)
    (hs : target = triples + higher + err) :
    n / 50 ≤ target := by
  linarith [(abs_le.mp he).1]

/-- The generating polynomial counts cycles in the factor-count expansion. -/
noncomputable def cycleMoment (j : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ range (j + 1), (Nat.stirlingFirst j r : ℝ) * x ^ r

theorem cycleMoment_succ (j : ℕ) (x : ℝ) :
    cycleMoment (j + 1) x = (j + x) * cycleMoment j x := by
  have h : (∑ r ∈ range (j + 1), (Nat.stirlingFirst j (r + 1) : ℝ) * x ^ (r + 1)) =
      cycleMoment j x - (Nat.stirlingFirst j 0 : ℝ) := by
    have he := Finset.sum_range_succ' (fun r => (Nat.stirlingFirst j r : ℝ) * x ^ r) (j + 1)
    rw [Finset.sum_range_succ, Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self j)] at he
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one] at he
    exact eq_sub_of_add_eq he.symm
  have hz : (j : ℝ) * Nat.stirlingFirst j 0 = 0 := by cases j <;> simp
  unfold cycleMoment at h ⊢
  rw [Finset.sum_range_succ']
  simp only [Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_mul, add_zero,
    Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [h]
  simp_rw [pow_succ, ← mul_assoc, ← Finset.sum_mul]
  linear_combination -hz

/-- Removing the single-cycle contribution after projection onto odd
cycle counts gives the numerator of the degree-j monomial mean. -/
theorem odd_composite_cycle_moment (k : ℕ) :
    (cycleMoment (k + 2) 1 - cycleMoment (k + 2) (-1)) / 2 -
      Nat.stirlingFirst (k + 2) 1 =
      ((k + 2).factorial : ℝ) / 2 - (k + 1).factorial := by
  have hpos (j : ℕ) : cycleMoment j 1 = j.factorial := by
    induction j with
    | zero => simp [cycleMoment]
    | succ j ih => rw [cycleMoment_succ, ih, Nat.factorial_succ]; push_cast; ring
  have hneg : cycleMoment (k + 2) (-1) = 0 := by
    induction k with
    | zero => rw [cycleMoment_succ]; norm_num
    | succ k ih => rw [cycleMoment_succ, ih, mul_zero]
  rw [hpos, hneg, sub_zero, Nat.stirlingFirst_one_right]

/-- A pointwise proxy larger than its absolute transfer error must carry
more than half the total target mass on every nonempty block of intervals. -/
theorem half_mass_of_proxy_dominates_error {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (target proxy : ι → ℝ) (h : ∀ i ∈ s, |target i - proxy i| < proxy i) :
    (∑ i ∈ s, target i) < 2 * ∑ i ∈ s, proxy i := by
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum_of_nonempty hs
  intro i hi
  linarith [le_abs_self (target i - proxy i), h i hi]

/-- Rational arithmetic for the normalized degree-five mean once the
three- and five-prime simplex integrals have been evaluated. -/
theorem degree_five_mean_constant :
    let s : ℝ := 47/50
    let F := fun x : ℝ => x - x^3/24 + x^5/1280
    let Z := F (3-s) - F (-s)
    ((2/3) * (1/4 - 3/64 * ((1-s)^2 + 1/6)) - (1/90)*(3/32)) / Z =
      769460000 / 12627385029 := by norm_num

/-- A polynomial divisor cutoff vanishes identically beyond its degree,
even when all prime logarithms are distinct. -/
theorem subset_polynomial_degree_cutoff {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (P : Polynomial ℝ) (hd : P.natDegree < s.card) :
    ∑ u ∈ s.powerset, (-1 : ℝ) ^ u.card * P.eval (∑ i ∈ u, a i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp at hd
  | @insert j s hj ih =>
    by_cases hp : P = 0
    · simp [hp]
    let D := P - Polynomial.taylor (a j) P
    have heq : (∑ u ∈ (insert j s).powerset,
        (-1 : ℝ) ^ u.card * P.eval (∑ i ∈ u, a i)) =
        ∑ u ∈ s.powerset, (-1 : ℝ) ^ u.card * D.eval (∑ i ∈ u, a i) := by
      rw [Finset.sum_powerset_insert hj, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      have hju := Finset.notMem_mono (Finset.mem_powerset.mp hu) hj
      simp only [D, Polynomial.eval_sub, Polynomial.taylor_eval, Finset.sum_insert hju,
        Finset.card_insert_of_notMem hju, pow_succ, add_comm (a j)]
      ring
    rw [heq]
    by_cases hD : D = 0
    · simp [hD]
    have hlt : D.degree < P.degree := Polynomial.degree_sub_lt_left
      (Polynomial.degree_taylor _ _).symm hp (by rw [Polynomial.leadingCoeff_taylor])
    rw [Polynomial.degree_eq_natDegree hD, Polynomial.degree_eq_natDegree hp] at hlt
    have hnat : D.natDegree < P.natDegree := by exact_mod_cast hlt
    rw [Finset.card_insert_of_notMem hj] at hd
    exact ih D (by omega)

/-- The Fourier transform of a squarefree divisor difference gains one
small factor for each prime with small normalized logarithm. -/
theorem subset_phase_product_bound {ι : Type*} (s : Finset ι) (phase : ι → ℝ) :
    ‖∑ u ∈ s.powerset, ∏ i ∈ u, -Complex.exp (Complex.I * (phase i : ℂ))‖ ≤
      ∏ i ∈ s, min 2 |phase i| := by
  rw [← Finset.prod_one_add, Complex.norm_prod]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro i _
  rw [← sub_eq_add_neg, norm_sub_rev]
  apply le_min
  · simpa [one_add_one_eq_two] using norm_sub_le (Complex.exp (Complex.I * (phase i : ℂ))) 1
  · exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Cauchy on the row and block index leaves correlations only between
two column indices in the same block. -/
theorem short_block_correlation_bound {ι κ : Type*} (rows : Finset ι)
    (cols : ι → Finset κ) (a : ι → ℂ) (z : ι → κ → ℂ) :
    ‖∑ i ∈ rows, a i * ∑ j ∈ cols i, z i j‖ ^ 2 ≤
      (∑ i ∈ rows, ‖a i‖ ^ 2) *
        ∑ i ∈ rows, ∑ j ∈ cols i, ∑ k ∈ cols i,
          (z i j * (starRingEnd ℂ) (z i k)).re := by
  have hexp (i : ι) : ‖∑ j ∈ cols i, z i j‖ ^ 2 =
      ∑ j ∈ cols i, ∑ k ∈ cols i, (z i j * (starRingEnd ℂ) (z i k)).re := by
    have h := congrArg Complex.re (Complex.mul_conj' (∑ j ∈ cols i, z i j))
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
    simpa [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum, mul_comm] using h.symm
  simp_rw [← hexp]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp_rw [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Absolute exponents for Type I, the within-block diagonal, and the
two terms of the second derivative test after averaging the shifts. -/
theorem short_block_exponent_margins {p v : ℝ} (hp : p ≤ 1.114) (hv : v ≤ 0.540) :
    p + 1.0001 * (13/84) - 0.540/2 + 0.0002 < 0.9999 ∧
    p - 0.229/2 + 0.0002 < 0.9999 ∧
    p + (1.0001+0.229-v)/4 - (p-v)/2 + 0.0002 < 0.9999 ∧
    p - (0.8858+0.229-v)/4 + 0.0002 < 0.9999 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- A single test set witnessing a lower bound for each cutoff also
witnesses that bound for the positive part of every convex mixture. -/
theorem common_cutoff_witness {ι κ : Type*} (windows : Finset ι) (points test : Finset κ)
    (ht : test ⊆ points) (w : ι → ℝ) (v : ι → κ → ℝ) {c : ℝ}
    (hw : ∀ i ∈ windows, 0 ≤ w i) (hs : ∑ i ∈ windows, w i = 1)
    (h : ∀ i ∈ windows, c ≤ ∑ t ∈ test, v i t) :
    c ≤ ∑ t ∈ points, max (∑ i ∈ windows, w i * v i t) 0 := by
  calc
    c = ∑ i ∈ windows, w i * c := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ ∑ i ∈ windows, w i * ∑ t ∈ test, v i t :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
    _ = ∑ t ∈ test, ∑ i ∈ windows, w i * v i t := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ t ∈ test, max (∑ i ∈ windows, w i * v i t) 0 :=
      Finset.sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => le_max_right _ _)

/-- Testing the columns occupied in the short window preserves a fixed
fraction of its incidence count if each long-window column has bounded count. -/
theorem short_support_column_test {ι : Type*} (cols : Finset ι) (short long : ι → ℝ)
    {scale cap : ℝ} (hscale : 0 ≤ scale) (hcap : 0 ≤ cap)
    (hshort : ∀ j ∈ cols, short j = 0 ∨ 1 ≤ short j)
    (hlong : ∀ j ∈ cols, long j ≤ cap) :
    (1 - scale * cap) * (∑ j ∈ cols, short j) ≤
      ∑ j ∈ cols.filter (fun j => 0 < short j), (short j - scale * long j) := by
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j hj
  rcases hshort j hj with h | h
  · simp [h]
  · rw [if_pos (zero_lt_one.trans_le h)]
    have hbound : long j ≤ cap * short j :=
      (hlong j hj).trans (by simpa using mul_le_mul_of_nonneg_left h hcap)
    calc
      _ = short j - scale * (cap * short j) := by ring
      _ ≤ short j - scale * long j :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hbound hscale) _

/-- A selected entry in each row survives averaging additive-character
product tests. This detects sparse diagonals in short-interval matrices. -/
theorem exists_character_test_of_selected_entries {ι : Type*} {N : ℕ} [NeZero N]
    (s : Finset ι) (t : Finset (ZMod N)) (k : ι → ZMod N) (M : ι → ZMod N → ℝ)
    (hk : ∀ i ∈ s, k i ∈ t) :
    ∃ a : ZMod N, (∑ i ∈ s, M i (k i)) ≤
      ∑ i ∈ s, ∑ j ∈ t, M i j * (ZMod.stdAddChar ((j - k i) * a)).re := by
  classical
  let F (a : ZMod N) : ℝ := ∑ i ∈ s, ∑ j ∈ t, M i j * (ZMod.stdAddChar ((j - k i) * a)).re
  have hchar (i : ι) (j : ZMod N) :
      (∑ a : ZMod N, (ZMod.stdAddChar ((j - k i) * a)).re) =
        if j = k i then (N : ℝ) else 0 := by
    rw [← Complex.re_sum]
    by_cases hj : j = k i
    · simp [hj, ZMod.card]
    · rw [if_neg hj]
      change (∑ a : ZMod N, (ZMod.stdAddChar.mulShift (j - k i)) a).re = 0
      rw [AddChar.sum_eq_zero_of_ne_one
        (ZMod.isPrimitive_stdAddChar N (sub_ne_zero.mpr hj)), Complex.zero_re]
  have hsum : (∑ a, F a) = (N : ℝ) * ∑ i ∈ s, M i (k i) := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ t, M i j * ∑ a : ZMod N, (ZMod.stdAddChar ((j - k i) * a)).re := by
        dsimp [F]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [hchar, mul_ite, mul_zero, Finset.sum_ite_eq', hk i hi, if_true]
        exact mul_comm _ _
  by_contra! h
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ZMod N))
    (fun a _ => h a)
  rw [hsum] at hlt
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, lt_self_iff_false] at hlt

/-- On the central range of rows the fractional-part probe advances by a
bounded positive step for either Oppermann endpoint. -/
theorem oppermann_central_row_step {n x m : ℝ} (hn : 25 ≤ n)
    (hxlo : n * (n - 1) ≤ x) (hxhi : x ≤ n ^ 2)
    (hmlo : 11 * n / 10 ≤ m) (hmhi : m + 1 ≤ 6 * n / 5) :
    1 / 6 ≤ (m + 1 + x / (m + 1)) - (m + x / m) ∧
      (m + 1 + x / (m + 1)) - (m + x / m) ≤ 1 / 3 := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m + 1 := by linarith
  have hden := mul_pos hm0 hm1
  have hstep :
      (m + 1 + x / (m + 1)) - (m + x / m) = 1 - x / (m * (m + 1)) := by
    field_simp [hm0.ne', hm1.ne']
    ring
  have hlo : (11 * n / 10) * (11 * n / 10) ≤ m * (m + 1) :=
    mul_le_mul hmlo (by linarith) (by linarith) hm0.le
  have hhi : m * (m + 1) ≤ (6 * n / 5) * (6 * n / 5) :=
    mul_le_mul (by linarith) hmhi hm1.le (by linarith)
  have hbase : (24 / 25 : ℝ) * n ^ 2 ≤ n * (n - 1) := by
    nlinarith [mul_nonneg (show 0 ≤ n by linarith) (sub_nonneg.mpr hn)]
  rw [hstep]
  constructor
  · have hupper : x / (m * (m + 1)) ≤ 5 / 6 := by
      rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg n]
    linarith
  · rw [sub_le_comm, le_div_iff₀ hden]
    nlinarith

#print axioms compact_grid_support
#print axioms zeroCorrection_eq_criticalLine_sum
#print axioms triangular_cutoff_cosine_nonneg
#print axioms typeII_prime_power_split
#print axioms weighted_interval_incidence_le
#print axioms square_cofactor_card_le
#print axioms moebius_sum_of_single_prime_factors
#print axioms moebius_typeII_sign_of_squarefree
#print axioms moebius_divisor_pairing
#print axioms symmetric_marked_divisor_sum
#print axioms two_small_prime_ramp
#print axioms three_small_prime_ramp
#print axioms five_factor_negative_band
#print axioms bandOverlap_reflect
#print axioms bandOverlap_box_lower
#print axioms five_factor_overlap_identity
#print axioms cofactor_window_iff
#print axioms moebius_cofactor_boundary
#print axioms moebius_complementary_boundary
#print axioms moebius_complementary_boundary_eq_neg_one
#print axioms moebius_marked_semiprime_coefficient
#print axioms semiprime_high_typeII_coefficient
#print axioms squarefree_moebius_log_swap
#print axioms truncated_moebius_log_of_large_prime
#print axioms midpoint_log_coefficient_large_prime
#print axioms log_coefficient_of_large_prime
#print axioms odd_squarefree_centered_log_split
#print axioms even_squarefree_half_moebius_eq_zero
#print axioms upper_moebius_of_large_prime
#print axioms upper_moebius_near_midpoint_prime
#print axioms upper_moebius_near_midpoint_two_primes
#print axioms upper_moebius_divisor_slice
#print axioms prime_indicator_eq_midpoint_moebius
#print axioms moebius_complement_value
#print axioms upper_moebius_eq_short_cofactor
#print axioms truncated_inclusion_exclusion_error
#print axioms truncated_prime_factor_sieve_error
#print axioms weighted_sieve_truncation_moment
#print axioms ordered_sieve_block_difference
#print axioms amplified_sieve_block_error
#print axioms abs_subset_transform_tail
#print axioms rational_log_ratio_lower
#print axioms sum_gcd_weight_eq_totient_sum
#print axioms sum_gcd_function_eq_moebius_sum
#print axioms sum_mul_mod_eq_gcd_sum
#print axioms sum_abs_residue_error_le
#print axioms abs_factor_count_tail_le
#print axioms abs_log_weight_replacement_le
#print axioms balanced_triple_product_ge
#print axioms poisson_mode_support_diameter
#print axioms poisson_mode_count_mul_width_le
#print axioms reciprocal_polynomial_error
#print axioms poisson_padded_support_bound
#print axioms weighted_midpoint_layer_cancel
#print axioms midpoint_weight_negative_boundary
#print axioms five_factor_midpoint_weight_le
#print axioms poissonHeisenberg_lattice_invariant
#print axioms poisson_horizontal_phase_sub_le
#print axioms exists_character_test_of_selected_entries
#print axioms balanced_triple_clip_lower
#print axioms unbalanced_triple_clip
#print axioms inner_triple_clip_lower
#print axioms symmetric_triple_cutoff
#print axioms concentrated_triple_profile
#print axioms triple_clip_local_budget
#print axioms odd_composite_cycle_moment
#print axioms half_mass_of_proxy_dominates_error
#print axioms degree_five_mean_constant
#print axioms subset_polynomial_degree_cutoff
#print axioms subset_phase_product_bound
#print axioms short_block_correlation_bound
#print axioms short_block_exponent_margins
#print axioms common_cutoff_witness
#print axioms short_support_column_test
#print axioms oppermann_central_row_step
#print axioms vaughan_decomposition
#print axioms moebius_truncated_decomposition
#print axioms moebius_fivefold_truncated_decomposition
#print axioms typeII_coefficient_decomposition
#print axioms boxTransform_eq_integral
#print axioms boxTransform_close_to_imaginary
#print axioms boxMellin_high_band
#print axioms sum_high_bands_at_grid_scale
#print axioms weighted_vonMangoldt_split
#print axioms proper_power_weight_le
#print axioms eventually_oppermann_of_window

end A008621ZeroWindow
