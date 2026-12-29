/-
Copyright (c) 2026 Hermann-SW. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Hermann-SW
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Reciprocal Binomial Double Series (Classical Proof over `ℝ`)

Proves using Mathlib's `ℝ` and `tsum` (`∑'`) that the double series of reciprocal binomial
coefficients converges to `3 / 2`:
`∑' j : ℕ, ∑' i : ℕ, (((i + j + 4).choose (j + 2) : ℝ)⁻¹) = 3 / 2`.
-/

@[expose] public section

open Finset Filter Topology

/-!
### Auxiliary Binomial Identities and Bounds
-/

/-- Cleared-fraction form of the Pascal-type telescoping identity in `ℕ`,
avoiding natural number subtraction (`tsub`). -/
lemma choose_telescope_nat (n j : ℕ) :
    (j + 1) * (n + 1).choose (j + 1) * n.choose (j + 1) +
      (j + 2) * (n + 1).choose (j + 2) * n.choose (j + 1) =
    (j + 2) * (n + 1).choose (j + 2) * (n + 1).choose (j + 1) := by
  calc
    (j + 1) * (n + 1).choose (j + 1) * n.choose (j + 1) +
        (j + 2) * (n + 1).choose (j + 2) * n.choose (j + 1)
      = (n + 1).choose (j + 1) * (j + 1) * n.choose (j + 1) +
        (n + 1).choose (j + 2) * (j + 2) * n.choose (j + 1) := by ring
    _ = (n + 1) * n.choose j * n.choose (j + 1) +
        (n + 1) * n.choose (j + 1) * n.choose (j + 1) := by
      rw [← Nat.add_one_mul_choose_eq n j, ← Nat.add_one_mul_choose_eq n (j + 1)]
    _ = (n + 1) * n.choose (j + 1) * (n.choose j + n.choose (j + 1)) := by ring
    _ = (n + 1).choose (j + 2) * (j + 2) * (n + 1).choose (j + 1) := by
      rw [Nat.add_one_mul_choose_eq n (j + 1), ← Nat.choose_succ_succ n j]
    _ = (j + 2) * (n + 1).choose (j + 2) * (n + 1).choose (j + 1) := by ring

/-- Reciprocal binomial telescoping step for the inner sum over `ℝ`. -/
lemma inv_choose_eq_sub (i j : ℕ) :
    (((i + j + 4).choose (j + 2) : ℝ)⁻¹) =
      ((j : ℝ) + 2) / ((j : ℝ) + 1) * (((i + j + 3).choose (j + 1) : ℝ)⁻¹) -
      ((j : ℝ) + 2) / ((j : ℝ) + 1) * (((i + 1 + j + 3).choose (j + 1) : ℝ)⁻¹) := by
  set n := i + j + 3
  have hn : i + j + 4 = n + 1 := rfl
  have hn' : i + 1 + j + 3 = n + 1 := by omega
  rw [hn, hn']
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hc1 : (n.choose (j + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : ((n + 1).choose (j + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc3 : ((n + 1).choose (j + 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h_id :
      ((j : ℝ) + 1) * ((n + 1).choose (j + 1) : ℝ) * (n.choose (j + 1) : ℝ) +
        ((j : ℝ) + 2) * ((n + 1).choose (j + 2) : ℝ) * (n.choose (j + 1) : ℝ) =
      ((j : ℝ) + 2) * ((n + 1).choose (j + 2) : ℝ) * ((n + 1).choose (j + 1) : ℝ) := by
    exact_mod_cast choose_telescope_nat n j
  field_simp
  linarith

/-- Evaluates `2 * C(j + 3, j + 1) = (j + 3)(j + 2)` without division or `tsub`. -/
lemma choose_add_three_mul_two (j : ℕ) :
    (j + 3).choose (j + 1) * 2 = (j + 3) * (j + 2) := by
  rw [@Nat.choose_symm_add (j + 1) 2, ← Nat.add_one_mul_choose_eq (j + 2) 1, Nat.choose_one_right]

/-- Linear lower bound `N ≤ C(N + j + 3, j + 1)` used to show the telescoping tail vanishes. -/
lemma le_choose_add_three (j N : ℕ) : N ≤ (N + j + 3).choose (j + 1) := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    have hpos : 1 ≤ (N + j + 3).choose j := Nat.choose_pos (by omega)
    have hpas : (N + 1 + j + 3).choose (j + 1) =
        (N + j + 3).choose j + (N + j + 3).choose (j + 1) := by
      rw [show N + 1 + j + 3 = N + j + 3 + 1 by omega]
      exact Nat.choose_succ_succ (N + j + 3) j
    omega

/-!
### 1. Inner Sum Lemma
-/

/-- `HasSum` form of the inner sum (for shifted index `j + 2`). -/
lemma hasSum_inner (j : ℕ) :
    HasSum (fun i : ℕ => (((i + j + 4).choose (j + 2) : ℝ)⁻¹))
      (2 / (((j : ℝ) + 1) * ((j : ℝ) + 3))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
  let g : ℕ → ℝ := fun i =>
    ((j : ℝ) + 2) / ((j : ℝ) + 1) * (((i + j + 3).choose (j + 1) : ℝ)⁻¹)
  have h_tele : ∀ N : ℕ,
      (∑ i ∈ range N, (((i + j + 4).choose (j + 2) : ℝ)⁻¹)) = g 0 - g N := fun N => by
    calc (∑ i ∈ range N, (((i + j + 4).choose (j + 2) : ℝ)⁻¹))
      _ = ∑ i ∈ range N, (g i - g (i + 1)) :=
        sum_congr rfl fun i _ => inv_choose_eq_sub i j
      _ = g 0 - g N := sum_range_sub' g N
  have hg0 : g 0 = 2 / (((j : ℝ) + 1) * ((j : ℝ) + 3)) := by
    dsimp [g]
    rw [Nat.zero_add]
    have h_ch : ((j + 3).choose (j + 1) : ℝ) = ((j : ℝ) + 3) * ((j : ℝ) + 2) / 2 := by
      linarith [show ((j + 3).choose (j + 1) : ℝ) * 2 = ((j : ℝ) + 3) * ((j : ℝ) + 2) by
        exact_mod_cast choose_add_three_mul_two j]
    rw [h_ch]
    field_simp
  have h_inv_zero : Tendsto (fun N : ℕ => (((N + j + 3).choose (j + 1) : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <|
      tendsto_atTop_mono (fun N => by exact_mod_cast le_choose_add_three j N)
        tendsto_natCast_atTop_atTop
  have hgN : Tendsto g atTop (𝓝 0) := by
    simpa [mul_zero] using h_inv_zero.const_mul (((j : ℝ) + 2) / ((j : ℝ) + 1))
  simpa [hg0, sub_zero] using (tendsto_const_nhds.sub hgN).congr (fun N => (h_tele N).symm)

/-- **Inner Sum Lemma**: Closed form of `∑' i, C(i + j + 4, j + 2)⁻¹`. -/
lemma inner_sum_choose (j : ℕ) :
    (∑' i : ℕ, (((i + j + 4).choose (j + 2) : ℝ)⁻¹)) =
      2 / (((j : ℝ) + 1) * ((j : ℝ) + 3)) :=
  (hasSum_inner j).tsum_eq

/-!
### 2. Outer Sum Theorem
-/

/-- `HasSum` form of the outer sum, converting the 2-step telescope `1/(j+1) - 1/(j+3)`
into a 1-step telescope `H j - H (j + 1)` with `H j = 1/(j+1) + 1/(j+2)`. -/
lemma hasSum_outer :
    HasSum (fun j : ℕ => 2 / (((j : ℝ) + 1) * ((j : ℝ) + 3))) (3 / 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity)]
  let H : ℕ → ℝ := fun j => (((j : ℝ) + 1)⁻¹) + (((j : ℝ) + 2)⁻¹)
  have h_step : ∀ j : ℕ, 2 / (((j : ℝ) + 1) * ((j : ℝ) + 3)) = H j - H (j + 1) := fun j => by
    dsimp [H]
    push_cast
    field_simp
    ring
  have h_tele : ∀ N : ℕ,
      (∑ j ∈ range N, (2 / (((j : ℝ) + 1) * ((j : ℝ) + 3)))) = H 0 - H N := fun N => by
    calc (∑ j ∈ range N, (2 / (((j : ℝ) + 1) * ((j : ℝ) + 3))))
      _ = ∑ j ∈ range N, (H j - H (j + 1)) := sum_congr rfl fun j _ => h_step j
      _ = H 0 - H N := sum_range_sub' H N
  have hH0 : H 0 = 3 / 2 := by
    dsimp [H]
    norm_num
  have h1 : Tendsto (fun N : ℕ => (((N : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <|
      tendsto_atTop_mono (fun N => by linarith) tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => (((N : ℝ) + 2)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <|
      tendsto_atTop_mono (fun N => by linarith) tendsto_natCast_atTop_atTop
  have hHN : Tendsto H atTop (𝓝 0) := by
    simpa using h1.add h2
  simpa [hH0, sub_zero] using (tendsto_const_nhds.sub hHN).congr (fun N => (h_tele N).symm)

/-- **Outer Sum Theorem**: The double series of reciprocal binomial coefficients equals `3 / 2`. -/
theorem outer_sum :
    (∑' j : ℕ, ∑' i : ℕ, (((i + j + 4).choose (j + 2) : ℝ)⁻¹)) = 3 / 2 := by
  simp_rw [inner_sum_choose]
  exact hasSum_outer.tsum_eq

#print axioms outer_sum

end
