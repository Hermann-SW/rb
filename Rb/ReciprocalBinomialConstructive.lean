/-
Copyright (c) 2026 Hermann-SW. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Hermann-SW
-/
module

public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Reciprocal Binomial Double Series (Constructive Proof, `propext` Only)

Mathlib's `∑'` (`tsum`), `ℝ`, and even Lean core's `Rat.add` (as well as `omega`/`linarith`
on `ℤ`) depend on `Classical.choice`. To obtain a completely choice-free proof depending
only on `propext` (no `Classical.choice` and no `Quot.sound`), this file works with explicit
fractions `num / den` (`den > 0`), recursive partial sums, and the standard `ε`-`N`
definition of infinite series convergence.
-/

@[expose] public section

namespace ReciprocalBinomialConstructive

/-!
### Constructive Rational Numbers (`Frac`)
-/

private lemma int_add_neg_eq_add_neg {a b c d : ℤ} (h : a + d = c + b) :
    a + -b = c + -d := by
  have h1 : (b + d) + (a + -b) = (b + d) + (c + -d) := by
    have hl : (b + d) + (a + -b) = a + d := by
      rw [Int.add_comm b d, Int.add_assoc d b, Int.add_comm b (a + -b),
        Int.add_assoc a (-b) b, Int.add_left_neg, Int.add_zero, Int.add_comm]
    have hr : (b + d) + (c + -d) = c + b := by
      rw [Int.add_assoc b d, Int.add_comm d (c + -d),
        Int.add_assoc c (-d) d, Int.add_left_neg, Int.add_zero, Int.add_comm]
    rw [hl, hr, h]
  exact Int.add_left_cancel h1

private lemma int_add_neg_eq {a b c : ℤ} (h : a = c + b) : a + -b = c := by
  have h' : a + 0 = c + b := by rw [Int.add_zero]; exact h
  have hres := int_add_neg_eq_add_neg h'
  rw [Int.neg_zero, Int.add_zero] at hres
  exact hres

private lemma int_eq_add_neg {a b c : ℤ} (h : a + c = b) : a = b + -c :=
  (int_add_neg_eq h.symm).symm

/-- Exact rational numbers represented as pairs `(num, den)` with `0 < den`.
Equality of rational values is given by cross-multiplication (`Frac.eqv`, written `≈`),
avoiding both `Classical.choice` and `Quot.sound`. -/
structure Frac where
  num : ℤ
  den : ℕ
  den_pos : 0 < den

namespace Frac

def ofInt (n : ℤ) : Frac := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : ℕ) : Frac := ⟨n, 1, Nat.zero_lt_one⟩

instance (n : ℕ) : OfNat Frac n := ⟨ofNat n⟩
instance : NatCast Frac := ⟨ofNat⟩
instance : IntCast Frac := ⟨ofInt⟩

/-- Rational equivalence: `a.num / a.den = b.num / b.den`. -/
def eqv (a b : Frac) : Prop :=
  a.num * (b.den : ℤ) = b.num * (a.den : ℤ)

scoped infix:50 " ≈ " => Frac.eqv

/-- Strict order: `a.num / a.den < b.num / b.den`. -/
def lt (a b : Frac) : Prop :=
  a.num * (b.den : ℤ) < b.num * (a.den : ℤ)

/-- Non-strict order: `a.num / a.den ≤ b.num / b.den`. -/
def le (a b : Frac) : Prop :=
  a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ)

instance : LT Frac := ⟨lt⟩
instance : LE Frac := ⟨le⟩

def add (a b : Frac) : Frac :=
  ⟨a.num * (b.den : ℤ) + b.num * (a.den : ℤ), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Frac) : Frac :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Frac) : Frac :=
  add a (neg b)

def mul (a b : Frac) : Frac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Multiplicative inverse (sending `0` to `0`, matching Mathlib's `⁻¹`). -/
def inv (a : Frac) : Frac :=
  if h : 0 < a.num.natAbs then
    ⟨if 0 ≤ a.num then (a.den : ℤ) else -(a.den : ℤ), a.num.natAbs, h⟩
  else
    0

def div (a b : Frac) : Frac :=
  mul a (inv b)

def abs (a : Frac) : Frac :=
  ⟨(a.num.natAbs : ℤ), a.den, a.den_pos⟩

instance : Add Frac := ⟨add⟩
instance : Neg Frac := ⟨neg⟩
instance : Sub Frac := ⟨sub⟩
instance : Mul Frac := ⟨mul⟩
instance : Inv Frac := ⟨inv⟩
instance : Div Frac := ⟨div⟩

lemma den_pos_int (a : Frac) : (0 : ℤ) < (a.den : ℤ) :=
  Int.ofNat_lt.mpr a.den_pos

lemma eqv_refl (a : Frac) : a ≈ a := rfl

lemma eqv_symm {a b : Frac} (h : a ≈ b) : b ≈ a := h.symm

lemma eqv_trans {a b c : Frac} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  have hb : (b.den : ℤ) ≠ 0 := Int.ne_of_gt b.den_pos_int
  have h1 : a.num * (c.den : ℤ) * (b.den : ℤ) = c.num * (a.den : ℤ) * (b.den : ℤ) := by
    calc a.num * (c.den : ℤ) * (b.den : ℤ)
        = (a.num * (b.den : ℤ)) * (c.den : ℤ) := by ring
      _ = (b.num * (a.den : ℤ)) * (c.den : ℤ) := by rw [hab]
      _ = (b.num * (c.den : ℤ)) * (a.den : ℤ) := by ring
      _ = (c.num * (b.den : ℤ)) * (a.den : ℤ) := by rw [hbc]
      _ = c.num * (a.den : ℤ) * (b.den : ℤ) := by ring
  exact Int.eq_of_mul_eq_mul_right hb h1

lemma add_congr {a₁ a₂ b₁ b₂ : Frac} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
    a₁ + b₁ ≈ a₂ + b₂ := by
  change (a₁.num * (b₁.den : ℤ) + b₁.num * (a₁.den : ℤ)) * ((a₂.den * b₂.den : ℕ) : ℤ) =
    (a₂.num * (b₂.den : ℤ) + b₂.num * (a₂.den : ℤ)) * ((a₁.den * b₁.den : ℕ) : ℤ)
  rw [Int.natCast_mul, Int.natCast_mul]
  calc (a₁.num * (b₁.den : ℤ) + b₁.num * (a₁.den : ℤ)) * ((a₂.den : ℤ) * (b₂.den : ℤ))
      = (a₁.num * (a₂.den : ℤ)) * (b₁.den : ℤ) * (b₂.den : ℤ) +
        (b₁.num * (b₂.den : ℤ)) * (a₁.den : ℤ) * (a₂.den : ℤ) := by ring
    _ = (a₂.num * (a₁.den : ℤ)) * (b₁.den : ℤ) * (b₂.den : ℤ) +
        (b₂.num * (b₁.den : ℤ)) * (a₁.den : ℤ) * (a₂.den : ℤ) := by rw [ha, hb]
    _ = (a₂.num * (b₂.den : ℤ) + b₂.num * (a₂.den : ℤ)) * ((a₁.den : ℤ) * (b₁.den : ℤ)) := by ring

lemma sub_congr {a₁ a₂ b₁ b₂ : Frac} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
    a₁ - b₁ ≈ a₂ - b₂ := by
  apply add_congr ha
  change (-b₁.num) * (b₂.den : ℤ) = (-b₂.num) * (b₁.den : ℤ)
  rw [Int.neg_mul, Int.neg_mul, hb]

lemma abs_congr {a b : Frac} (h : a ≈ b) : a.abs ≈ b.abs := by
  change (a.num.natAbs : ℤ) * (b.den : ℤ) = (b.num.natAbs : ℤ) * (a.den : ℤ)
  have h1 : (a.num * (b.den : ℤ)).natAbs = (b.num * (a.den : ℤ)).natAbs :=
    congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  have h2 := congrArg (Int.ofNat) h1
  simpa only [Int.ofNat_eq_natCast, Int.natCast_mul] using h2

lemma lt_of_eqv_left {a b c : Frac} (hab : a ≈ b) (hbc : b < c) : a < c := by
  change a.num * (c.den : ℤ) < c.num * (a.den : ℤ)
  have hbd : (0 : ℤ) < (b.den : ℤ) := b.den_pos_int
  have had : (0 : ℤ) < (a.den : ℤ) := a.den_pos_int
  have hbc' : b.num * (c.den : ℤ) < c.num * (b.den : ℤ) := hbc
  have hmul : a.num * (c.den : ℤ) * (b.den : ℤ) < c.num * (a.den : ℤ) * (b.den : ℤ) := by
    calc a.num * (c.den : ℤ) * (b.den : ℤ)
        = (a.num * (b.den : ℤ)) * (c.den : ℤ) := by ring
      _ = (b.num * (a.den : ℤ)) * (c.den : ℤ) := by rw [hab]
      _ = (b.num * (c.den : ℤ)) * (a.den : ℤ) := by ring
      _ < (c.num * (b.den : ℤ)) * (a.den : ℤ) := Int.mul_lt_mul_of_pos_right hbc' had
      _ = c.num * (a.den : ℤ) * (b.den : ℤ) := by ring
  exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hbd)

lemma lt_of_le_of_lt {a b c : Frac} (hab : a ≤ b) (hbc : b < c) : a < c := by
  change a.num * (c.den : ℤ) < c.num * (a.den : ℤ)
  have hbd : (0 : ℤ) < (b.den : ℤ) := b.den_pos_int
  have hcd : (0 : ℤ) < (c.den : ℤ) := c.den_pos_int
  have had : (0 : ℤ) < (a.den : ℤ) := a.den_pos_int
  have hab' : a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ) := hab
  have hbc' : b.num * (c.den : ℤ) < c.num * (b.den : ℤ) := hbc
  have h1 : a.num * (b.den : ℤ) * (c.den : ℤ) ≤ b.num * (a.den : ℤ) * (c.den : ℤ) :=
    Int.mul_le_mul_of_nonneg_right hab' (Int.le_of_lt hcd)
  have h2 : b.num * (c.den : ℤ) * (a.den : ℤ) < c.num * (b.den : ℤ) * (a.den : ℤ) :=
    Int.mul_lt_mul_of_pos_right hbc' had
  have hmul : a.num * (c.den : ℤ) * (b.den : ℤ) < c.num * (a.den : ℤ) * (b.den : ℤ) := by
    calc a.num * (c.den : ℤ) * (b.den : ℤ)
        = a.num * (b.den : ℤ) * (c.den : ℤ) := by ring
      _ ≤ b.num * (a.den : ℤ) * (c.den : ℤ) := h1
      _ = b.num * (c.den : ℤ) * (a.den : ℤ) := by ring
      _ < c.num * (b.den : ℤ) * (a.den : ℤ) := h2
      _ = c.num * (a.den : ℤ) * (b.den : ℤ) := by ring
  exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hbd)

lemma add_lt_add {a₁ a₂ b₁ b₂ : Frac} (ha : a₁ < a₂) (hb : b₁ < b₂) :
    a₁ + b₁ < a₂ + b₂ := by
  change (a₁.num * (b₁.den : ℤ) + b₁.num * (a₁.den : ℤ)) * ((a₂.den * b₂.den : ℕ) : ℤ) <
    (a₂.num * (b₂.den : ℤ) + b₂.num * (a₂.den : ℤ)) * ((a₁.den * b₁.den : ℕ) : ℤ)
  rw [Int.natCast_mul, Int.natCast_mul]
  have ha1 : (0 : ℤ) < (a₁.den : ℤ) := a₁.den_pos_int
  have ha2 : (0 : ℤ) < (a₂.den : ℤ) := a₂.den_pos_int
  have hb1 : (0 : ℤ) < (b₁.den : ℤ) := b₁.den_pos_int
  have hb2 : (0 : ℤ) < (b₂.den : ℤ) := b₂.den_pos_int
  have ha' : a₁.num * (a₂.den : ℤ) < a₂.num * (a₁.den : ℤ) := ha
  have hb' : b₁.num * (b₂.den : ℤ) < b₂.num * (b₁.den : ℤ) := hb
  have h1 : a₁.num * (a₂.den : ℤ) * ((b₁.den : ℤ) * (b₂.den : ℤ)) <
      a₂.num * (a₁.den : ℤ) * ((b₁.den : ℤ) * (b₂.den : ℤ)) :=
    Int.mul_lt_mul_of_pos_right ha' (Int.mul_pos hb1 hb2)
  have h2 : b₁.num * (b₂.den : ℤ) * ((a₁.den : ℤ) * (a₂.den : ℤ)) <
      b₂.num * (b₁.den : ℤ) * ((a₁.den : ℤ) * (a₂.den : ℤ)) :=
    Int.mul_lt_mul_of_pos_right hb' (Int.mul_pos ha1 ha2)
  calc (a₁.num * (b₁.den : ℤ) + b₁.num * (a₁.den : ℤ)) * ((a₂.den : ℤ) * (b₂.den : ℤ))
      = a₁.num * (a₂.den : ℤ) * ((b₁.den : ℤ) * (b₂.den : ℤ)) +
        b₁.num * (b₂.den : ℤ) * ((a₁.den : ℤ) * (a₂.den : ℤ)) := by ring
    _ < a₂.num * (a₁.den : ℤ) * ((b₁.den : ℤ) * (b₂.den : ℤ)) +
        b₂.num * (b₁.den : ℤ) * ((a₁.den : ℤ) * (a₂.den : ℤ)) := Int.add_lt_add h1 h2
    _ = (a₂.num * (b₂.den : ℤ) + b₂.num * (a₂.den : ℤ)) * ((a₁.den : ℤ) * (b₁.den : ℤ)) := by ring

lemma sub_sub_self_eqv (L T : Frac) : (L - T) - L ≈ -T := by
  change ((L.num * (T.den : ℤ) + (-T.num) * (L.den : ℤ)) * (L.den : ℤ) +
      (-L.num) * ((L.den * T.den : ℕ) : ℤ)) * (T.den : ℤ) =
    (-T.num) * (((L.den * T.den) * L.den : ℕ) : ℤ)
  simp only [Int.natCast_mul, Int.neg_mul, Int.add_mul]
  have h1 : L.num * (T.den : ℤ) * (L.den : ℤ) * (T.den : ℤ) +
      -(T.num * (L.den : ℤ) * (L.den : ℤ) * (T.den : ℤ)) +
      -(L.num * ((L.den : ℤ) * (T.den : ℤ)) * (T.den : ℤ)) =
      -(T.num * ((L.den : ℤ) * (T.den : ℤ) * (L.den : ℤ))) := by
    have hcomm : L.num * (T.den : ℤ) * (L.den : ℤ) * (T.den : ℤ) =
        L.num * ((L.den : ℤ) * (T.den : ℤ)) * (T.den : ℤ) := by ring
    have hT : T.num * (L.den : ℤ) * (L.den : ℤ) * (T.den : ℤ) =
        T.num * ((L.den : ℤ) * (T.den : ℤ) * (L.den : ℤ)) := by ring
    rw [hcomm, hT, Int.add_comm (L.num * _ * _), Int.add_assoc, Int.add_right_neg, Int.add_zero]
  exact h1

lemma abs_sub_le_abs_add_abs (a b c : Frac) :
    (a - c).abs ≤ (b - a).abs + (b - c).abs := by
  change ((a.num * (c.den : ℤ) + (-c.num) * (a.den : ℤ)).natAbs : ℤ) *
      (((b.den * a.den) * (b.den * c.den) : ℕ) : ℤ) ≤
    (((b.num * (a.den : ℤ) + (-a.num) * (b.den : ℤ)).natAbs : ℤ) * ((b.den * c.den : ℕ) : ℤ) +
      ((b.num * (c.den : ℤ) + (-c.num) * (b.den : ℤ)).natAbs : ℤ) * ((b.den * a.den : ℕ) : ℤ)) *
      ((a.den * c.den : ℕ) : ℤ)
  simp only [Int.natCast_mul]
  set x : ℤ := (b.num * (a.den : ℤ) + (-a.num) * (b.den : ℤ)) * (c.den : ℤ)
  set y : ℤ := (b.num * (c.den : ℤ) + (-c.num) * (b.den : ℤ)) * (a.den : ℤ)
  have hxy : y + (-x) = (a.num * (c.den : ℤ) + (-c.num) * (a.den : ℤ)) * (b.den : ℤ) := by
    dsimp [x, y]
    apply int_add_neg_eq
    simp only [Int.add_mul, Int.neg_mul]
    have hu : b.num * (c.den : ℤ) * (a.den : ℤ) = b.num * (a.den : ℤ) * (c.den : ℤ) := by ring
    have hv : c.num * (b.den : ℤ) * (a.den : ℤ) = c.num * (a.den : ℤ) * (b.den : ℤ) := by ring
    have hw : a.num * (c.den : ℤ) * (b.den : ℤ) = a.num * (b.den : ℤ) * (c.den : ℤ) := by ring
    rw [hu, hv, hw]
    set u := b.num * (a.den : ℤ) * (c.den : ℤ)
    set v := c.num * (a.den : ℤ) * (b.den : ℤ)
    set w := a.num * (b.den : ℤ) * (c.den : ℤ)
    calc u + -v
        = (w + -w) + (u + -v) := by rw [Int.add_right_neg, Int.zero_add]
      _ = w + (-w + (u + -v)) := by rw [Int.add_assoc]
      _ = w + ((-v + u) + -w) := by rw [Int.add_comm (-w), Int.add_comm u (-v)]
      _ = (w + -v) + (u + -w) := by rw [← Int.add_assoc, ← Int.add_assoc, Int.add_assoc (w + -v)]
  have htri_nat : (y + (-x)).natAbs ≤ x.natAbs + y.natAbs := by
    calc (y + (-x)).natAbs
        ≤ y.natAbs + (-x).natAbs := Int.natAbs_add_le y (-x)
      _ = y.natAbs + x.natAbs := by rw [Int.natAbs_neg]
      _ = x.natAbs + y.natAbs := Nat.add_comm _ _
  have htri : ((y + (-x)).natAbs : ℤ) ≤ (x.natAbs : ℤ) + (y.natAbs : ℤ) := by
    rw [← Int.natCast_add]
    exact Int.ofNat_le.mpr htri_nat
  rw [hxy] at htri
  have habs_lhs : (((a.num * (c.den : ℤ) + (-c.num) * (a.den : ℤ)) * (b.den : ℤ)).natAbs : ℤ) =
      ((a.num * (c.den : ℤ) + (-c.num) * (a.den : ℤ)).natAbs : ℤ) * (b.den : ℤ) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  have habs_x : (x.natAbs : ℤ) =
      ((b.num * (a.den : ℤ) + (-a.num) * (b.den : ℤ)).natAbs : ℤ) * (c.den : ℤ) := by
    dsimp [x]; rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  have habs_y : (y.natAbs : ℤ) =
      ((b.num * (c.den : ℤ) + (-c.num) * (b.den : ℤ)).natAbs : ℤ) * (a.den : ℤ) := by
    dsimp [y]; rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  rw [habs_lhs, habs_x, habs_y] at htri
  have hmul := Int.mul_le_mul_of_nonneg_right htri
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos a.den_pos_int c.den_pos_int) b.den_pos_int))
  set A : ℤ := ((a.num * (c.den : ℤ) + (-c.num) * (a.den : ℤ)).natAbs : ℤ)
  set B : ℤ := ((b.num * (a.den : ℤ) + (-a.num) * (b.den : ℤ)).natAbs : ℤ)
  set C : ℤ := ((b.num * (c.den : ℤ) + (-c.num) * (b.den : ℤ)).natAbs : ℤ)
  calc A * (((b.den : ℤ) * (a.den : ℤ)) * ((b.den : ℤ) * (c.den : ℤ)))
      = A * (b.den : ℤ) * ((a.den : ℤ) * (c.den : ℤ) * (b.den : ℤ)) := by ring
    _ ≤ (B * (c.den : ℤ) + C * (a.den : ℤ)) *
          ((a.den : ℤ) * (c.den : ℤ) * (b.den : ℤ)) := hmul
    _ = (B * ((b.den : ℤ) * (c.den : ℤ)) + C * ((b.den : ℤ) * (a.den : ℤ))) *
          ((a.den : ℤ) * (c.den : ℤ)) := by ring

lemma inv_natCast_eqv {n : ℕ} (hn : 0 < n) :
    ((n : Frac)⁻¹) ≈ ⟨1, n, hn⟩ := by
  have h1 : 0 < ((n : ℤ)).natAbs := by rw [Int.natAbs_natCast]; exact hn
  have h2 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  change (if h : 0 < ((n : ℤ)).natAbs then
    (⟨if 0 ≤ (n : ℤ) then (1 : ℤ) else -(1 : ℤ), ((n : ℤ)).natAbs, h⟩ : Frac)
    else 0) ≈ ⟨1, n, hn⟩
  split
  · change (if 0 ≤ (n : ℤ) then (1 : ℤ) else -(1 : ℤ)) * (n : ℤ) =
      (1 : ℤ) * (((n : ℤ)).natAbs : ℤ)
    split
    · rw [Int.natAbs_natCast]
    · contradiction
  · contradiction

lemma abs_neg_of_nonneg {a : Frac} (ha : 0 ≤ a.num) : (-a).abs ≈ a := by
  change ((-a.num).natAbs : ℤ) * (a.den : ℤ) = a.num * (a.den : ℤ)
  rw [Int.natAbs_neg, Int.natAbs_of_nonneg ha]

lemma pos_iff {a : Frac} : (0 : Frac) < a ↔ 0 < a.num := by
  change (0 : ℤ) * (a.den : ℤ) < a.num * (1 : ℤ) ↔ 0 < a.num
  rw [Int.zero_mul, Int.mul_one]

end Frac

open Frac

/-!
### Partial Sums and Constructive Series Convergence
-/

/-- Recursive partial sum `∑_{k=0}^{N-1} f k`. -/
def partialSum (f : ℕ → Frac) : ℕ → Frac
  | 0 => 0
  | n + 1 => partialSum f n + f n

lemma partialSum_congr {f g : ℕ → Frac} (h : ∀ k, f k ≈ g k) (N : ℕ) :
    partialSum f N ≈ partialSum g N := by
  induction N with
  | zero => exact eqv_refl _
  | succ n ih => exact add_congr ih (h n)

lemma partialSum_telescope (f g : ℕ → Frac) (hstep : ∀ k, f k ≈ g k - g (k + 1)) (N : ℕ) :
    partialSum f N ≈ g 0 - g N := by
  induction N with
  | zero =>
    change (0 : ℤ) * ((g 0).den * (g 0).den : ℕ) =
      ((g 0).num * ((g 0).den : ℤ) + (-(g 0).num) * ((g 0).den : ℤ)) * (1 : ℤ)
    rw [Int.zero_mul, Int.neg_mul, Int.add_right_neg, Int.zero_mul]
  | succ n ih =>
    have h1 : partialSum f n + f n ≈ (g 0 - g n) + (g n - g (n + 1)) :=
      add_congr ih (hstep n)
    have h2 : (g 0 - g n) + (g n - g (n + 1)) ≈ g 0 - g (n + 1) := by
      change (((g 0).num * ((g n).den : ℤ) + (-(g n).num) * ((g 0).den : ℤ)) *
          (((g n).den * (g (n + 1)).den : ℕ) : ℤ) +
        ((g n).num * ((g (n + 1)).den : ℤ) + (-(g (n + 1)).num) * ((g n).den : ℤ)) *
          (((g 0).den * (g n).den : ℕ) : ℤ)) *
          (((g 0).den * (g (n + 1)).den : ℕ) : ℤ) =
        ((g 0).num * ((g (n + 1)).den : ℤ) + (-(g (n + 1)).num) * ((g 0).den : ℤ)) *
          ((((g 0).den * (g n).den) * ((g n).den * (g (n + 1)).den) : ℕ) : ℤ)
      simp only [Int.natCast_mul, Int.add_mul, Int.neg_mul]
      set a0 := (g 0).num; set d0 : ℤ := ((g 0).den : ℤ)
      set a1 := (g n).num; set d1 : ℤ := ((g n).den : ℤ)
      set a2 := (g (n + 1)).num; set d2 : ℤ := ((g (n + 1)).den : ℤ)
      have hmid : a1 * d0 * (d1 * d2) * (d0 * d2) = a1 * d2 * (d0 * d1) * (d0 * d2) := by ring
      have hleft : a0 * d1 * (d1 * d2) * (d0 * d2) =
          a0 * d2 * (d0 * d1 * (d1 * d2)) := by ring
      have hright : a2 * d1 * (d0 * d1) * (d0 * d2) =
          a2 * d0 * (d0 * d1 * (d1 * d2)) := by ring
      rw [hmid, hleft, hright, Int.add_assoc, ← Int.add_assoc (-(a1 * d2 * (d0 * d1) * (d0 * d2))),
        Int.add_left_neg, Int.zero_add]
    exact eqv_trans h1 h2

/-- Standard `ε`-`N` convergence of the infinite series `∑_{k=0}^∞ f k = L`. -/
def HasSeriesSum (f : ℕ → Frac) (L : Frac) : Prop :=
  ∀ ε : Frac, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (partialSum f N - L).abs < ε

lemma HasSeriesSum.congr {f g : ℕ → Frac} {L : Frac}
    (hfg : ∀ k, f k ≈ g k) (hf : HasSeriesSum f L) : HasSeriesSum g L := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hf ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  have heqv : (partialSum g N - L).abs ≈ (partialSum f N - L).abs :=
    abs_congr (sub_congr (eqv_symm (partialSum_congr hfg N)) (eqv_refl L))
  exact lt_of_eqv_left heqv (hN₀ N hN)

/-- Constructive uniqueness of infinite series limits (no `Classical.choice`). -/
lemma HasSeriesSum.unique {f : ℕ → Frac} {L₁ L₂ : Frac}
    (h1 : HasSeriesSum f L₁) (h2 : HasSeriesSum f L₂) : L₁ ≈ L₂ := by
  by_cases hnum : (L₁ - L₂).num = 0
  · change L₁.num * (L₂.den : ℤ) = L₂.num * (L₁.den : ℤ)
    have hnum' : L₁.num * (L₂.den : ℤ) + -(L₂.num * (L₁.den : ℤ)) = 0 := by
      have h0 : L₁.num * (L₂.den : ℤ) + (-L₂.num) * (L₁.den : ℤ) = 0 := hnum
      rwa [Int.neg_mul] at h0
    calc L₁.num * (L₂.den : ℤ)
        = (L₁.num * (L₂.den : ℤ) + -(L₂.num * (L₁.den : ℤ))) + L₂.num * (L₁.den : ℤ) := by
          rw [Int.add_assoc, Int.add_left_neg, Int.add_zero]
      _ = 0 + L₂.num * (L₁.den : ℤ) := by rw [hnum']
      _ = L₂.num * (L₁.den : ℤ) := Int.zero_add _
  · exfalso
    have hpos_abs : 0 < (L₁ - L₂).num.natAbs := Int.natAbs_pos.mpr hnum
    let ε : Frac := ⟨((L₁ - L₂).num.natAbs : ℤ), 2 * (L₁ - L₂).den,
      Nat.mul_pos (Nat.succ_pos 1) (L₁ - L₂).den_pos⟩
    have hε : 0 < ε := pos_iff.mpr (Int.ofNat_lt.mpr hpos_abs)
    obtain ⟨N₁, hN₁⟩ := h1 ε hε
    obtain ⟨N₂, hN₂⟩ := h2 ε hε
    let N := max N₁ N₂
    have hlt1 : (partialSum f N - L₁).abs < ε := hN₁ N (Nat.le_max_left N₁ N₂)
    have hlt2 : (partialSum f N - L₂).abs < ε := hN₂ N (Nat.le_max_right N₁ N₂)
    have hsum_lt : (partialSum f N - L₁).abs + (partialSum f N - L₂).abs < ε + ε :=
      add_lt_add hlt1 hlt2
    have htri : (L₁ - L₂).abs < ε + ε :=
      lt_of_le_of_lt (abs_sub_le_abs_add_abs L₁ (partialSum f N) L₂) hsum_lt
    have hself : ε + ε ≈ (L₁ - L₂).abs := by
      change ((((L₁ - L₂).num.natAbs : ℤ) * ((2 * (L₁ - L₂).den : ℕ) : ℤ) +
        ((L₁ - L₂).num.natAbs : ℤ) * ((2 * (L₁ - L₂).den : ℕ) : ℤ)) * ((L₁ - L₂).den : ℤ)) =
        ((L₁ - L₂).num.natAbs : ℤ) * (((2 * (L₁ - L₂).den) * (2 * (L₁ - L₂).den) : ℕ) : ℤ)
      simp only [Int.natCast_mul]
      set m : ℤ := ((L₁ - L₂).num.natAbs : ℤ)
      set d : ℤ := ((L₁ - L₂).den : ℤ)
      ring
    have h1' : ((L₁ - L₂).abs).num * ((ε + ε).den : ℤ) <
        (ε + ε).num * (((L₁ - L₂).abs).den : ℤ) := htri
    have h2' : (ε + ε).num * (((L₁ - L₂).abs).den : ℤ) =
        ((L₁ - L₂).abs).num * ((ε + ε).den : ℤ) := hself
    rw [h2'] at h1'
    exact Int.lt_irrefl _ h1'

/-!
### Choice-Free Auxiliary Binomial Identities and Bounds
-/

lemma choose_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → n.choose k = 0
  | 0, _ + 1, _ => rfl
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, k + 1, h => by
    rw [Nat.choose_succ_succ,
      choose_eq_zero_of_lt (Nat.lt_of_succ_lt_succ h),
      choose_eq_zero_of_lt (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self k))]

lemma choose_self_nat : ∀ n : ℕ, n.choose n = 1
  | 0 => rfl
  | n + 1 => by
    rw [Nat.choose_succ_succ, choose_self_nat n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

lemma choose_pos_of_le : ∀ {n k : ℕ}, k ≤ n → 0 < n.choose k
  | _, 0, _ => by rw [Nat.choose_zero_right]; exact Nat.zero_lt_one
  | 0, k + 1, hk => absurd hk (Nat.not_succ_le_zero k)
  | n + 1, k + 1, hk => by
    rw [Nat.choose_succ_succ]
    exact Nat.add_pos_left (choose_pos_of_le (Nat.le_of_succ_le_succ hk)) _

lemma choose_succ_self (n : ℕ) : (n + 1).choose n = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, ih, choose_self_nat]

lemma choose_add_two_mul_two (n : ℕ) : (n + 2).choose n * 2 = (n + 2) * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, choose_succ_self (n + 1)]
    calc ((n + 2).choose n + (n + 2)) * 2
        = (n + 2).choose n * 2 + (n + 2) * 2 := by ring
      _ = (n + 2) * (n + 1) + (n + 2) * 2 := by rw [ih]
      _ = (n + 3) * (n + 2) := by ring

lemma choose_add_three_mul_two (j : ℕ) :
    (j + 3).choose (j + 1) * 2 = (j + 3) * (j + 2) :=
  choose_add_two_mul_two (j + 1)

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

lemma le_choose_add_three (j N : ℕ) : N ≤ (N + j + 3).choose (j + 1) := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    have hle : j ≤ N + j + 3 := Nat.le_trans (Nat.le_add_left j N) (Nat.le_add_right (N + j) 3)
    have hpos : 1 ≤ (N + j + 3).choose j := choose_pos_of_le hle
    have hpas : (N + 1 + j + 3).choose (j + 1) =
        (N + j + 3).choose j + (N + j + 3).choose (j + 1) := by
      rw [show N + 1 + j + 3 = (N + j + 3) + 1 by ring]
      exact Nat.choose_succ_succ (N + j + 3) j
    rw [hpas]
    calc N + 1
        = 1 + N := Nat.add_comm N 1
      _ ≤ (N + j + 3).choose j + (N + j + 3).choose (j + 1) := Nat.add_le_add hpos ih

/-!
### 1. Inner Sum Lemma
-/

def innerTerm (j i : ℕ) : Frac :=
  (((i + j + 4).choose (j + 2) : Frac)⁻¹)

def innerLimit (j : ℕ) : Frac :=
  ⟨2, (j + 1) * (j + 3), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩

lemma le_inner_den1 (i j : ℕ) : j + 1 ≤ i + j + 3 := by
  have h1 : j + 1 ≤ j + 3 := Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)) j
  have h2 : j + 3 ≤ i + (j + 3) := Nat.le_add_left _ i
  rw [show i + j + 3 = i + (j + 3) by ring]
  exact Nat.le_trans h1 h2

lemma le_inner_den2 (i j : ℕ) : j + 2 ≤ i + j + 4 := by
  have h1 : j + 2 ≤ j + 4 := Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)) j
  have h2 : j + 4 ≤ i + (j + 4) := Nat.le_add_left _ i
  rw [show i + j + 4 = i + (j + 4) by ring]
  exact Nat.le_trans h1 h2

def innerTail (j i : ℕ) : Frac :=
  ⟨((j + 2 : ℕ) : ℤ), (j + 1) * (i + j + 3).choose (j + 1),
    Nat.mul_pos (Nat.succ_pos _) (choose_pos_of_le (le_inner_den1 i j))⟩

lemma innerTerm_eqv_sub (j i : ℕ) :
    innerTerm j i ≈ innerTail j i - innerTail j (i + 1) := by
  have hpos : 0 < (i + j + 4).choose (j + 2) := choose_pos_of_le (le_inner_den2 i j)
  apply eqv_trans (inv_natCast_eqv hpos)
  set n := i + j + 3
  have hn : i + j + 4 = n + 1 := rfl
  have hn' : i + 1 + j + 3 = n + 1 := by dsimp [n]; ring
  change (1 : ℤ) * ((((j + 1) * n.choose (j + 1)) *
      ((j + 1) * (i + 1 + j + 3).choose (j + 1)) : ℕ) : ℤ) =
    ((((j + 2 : ℕ) : ℤ) * (((j + 1) * (i + 1 + j + 3).choose (j + 1) : ℕ) : ℤ) +
      (-((j + 2 : ℕ) : ℤ)) * (((j + 1) * n.choose (j + 1) : ℕ) : ℤ)) *
      (((i + j + 4).choose (j + 2) : ℕ) : ℤ))
  rw [hn, hn', Int.add_mul, Int.neg_mul, Int.neg_mul]
  simp only [Int.natCast_mul, Int.natCast_add]
  apply int_eq_add_neg
  have hid :
      (((j : ℤ) + 1) * ((n + 1).choose (j + 1) : ℤ) * (n.choose (j + 1) : ℤ) +
        ((j : ℤ) + 2) * ((n + 1).choose (j + 2) : ℤ) * (n.choose (j + 1) : ℤ)) =
      ((j : ℤ) + 2) * ((n + 1).choose (j + 2) : ℤ) * ((n + 1).choose (j + 1) : ℤ) := by
    have hnat := congrArg Int.ofNat (choose_telescope_nat n j)
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hnat
    exact hnat
  calc (1 : ℤ) * ((((j : ℤ) + 1) * (n.choose (j + 1) : ℤ)) *
          (((j : ℤ) + 1) * ((n + 1).choose (j + 1) : ℤ))) +
        ((j : ℤ) + 2) * (((j : ℤ) + 1) * (n.choose (j + 1) : ℤ)) *
          ((n + 1).choose (j + 2) : ℤ)
      = ((j : ℤ) + 1) *
        (((j : ℤ) + 1) * ((n + 1).choose (j + 1) : ℤ) * (n.choose (j + 1) : ℤ) +
          ((j : ℤ) + 2) * ((n + 1).choose (j + 2) : ℤ) * (n.choose (j + 1) : ℤ)) := by ring
    _ = ((j : ℤ) + 1) *
        (((j : ℤ) + 2) * ((n + 1).choose (j + 2) : ℤ) * ((n + 1).choose (j + 1) : ℤ)) := by
      rw [hid]
    _ = ((j : ℤ) + 2) * (((j : ℤ) + 1) * ((n + 1).choose (j + 1) : ℤ)) *
          ((n + 1).choose (j + 2) : ℤ) := by ring

lemma innerTail_zero_eqv (j : ℕ) : innerTail j 0 ≈ innerLimit j := by
  change (((j + 2 : ℕ) : ℤ)) * (((j + 1) * (j + 3) : ℕ) : ℤ) =
    (2 : ℤ) * (((j + 1) * (0 + j + 3).choose (j + 1) : ℕ) : ℤ)
  rw [Nat.zero_add]
  simp only [Int.natCast_mul, Int.natCast_add]
  have h2 : (((j + 3).choose (j + 1) : ℤ) * 2) = ((j : ℤ) + 3) * ((j : ℤ) + 2) := by
    have hnat := congrArg Int.ofNat (choose_add_three_mul_two j)
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hnat
    exact hnat
  calc ((j : ℤ) + 2) * (((j : ℤ) + 1) * ((j : ℤ) + 3))
      = ((j : ℤ) + 1) * (((j : ℤ) + 3) * ((j : ℤ) + 2)) := by ring
    _ = ((j : ℤ) + 1) * (((j + 3).choose (j + 1) : ℤ) * 2) := by rw [← h2]
    _ = (2 : ℤ) * (((j : ℤ) + 1) * ((j + 3).choose (j + 1) : ℤ)) := by ring

/-- Exact closed form of the `N`-th partial sum of the inner series. -/
lemma partialSum_inner (j N : ℕ) :
    partialSum (innerTerm j) N ≈ innerLimit j - innerTail j N :=
  eqv_trans
    (partialSum_telescope (innerTerm j) (innerTail j) (innerTerm_eqv_sub j) N)
    (sub_congr (innerTail_zero_eqv j) (eqv_refl _))

/-- **Inner Sum Lemma**: `∑_{i=0}^∞ 1 / C(i + j + 4, j + 2) = 2 / ((j + 1) * (j + 3))`. -/
lemma hasSeriesSum_inner (j : ℕ) :
    HasSeriesSum (innerTerm j) (innerLimit j) := by
  intro ε hε
  have hεnum : (1 : ℤ) ≤ ε.num := pos_iff.mp hε
  refine ⟨(j + 2) * ε.den + 1, fun N hN => ?_⟩
  have hdiff : partialSum (innerTerm j) N - innerLimit j ≈ -innerTail j N :=
    eqv_trans
      (sub_congr (partialSum_inner j N) (eqv_refl (innerLimit j)))
      (sub_sub_self_eqv (innerLimit j) (innerTail j N))
  have habs : (partialSum (innerTerm j) N - innerLimit j).abs ≈ innerTail j N :=
    eqv_trans (abs_congr hdiff) (abs_neg_of_nonneg (Int.natCast_nonneg (j + 2)))
  apply lt_of_eqv_left habs
  change (((j + 2 : ℕ) : ℤ)) * (ε.den : ℤ) <
    ε.num * (((j + 1) * (N + j + 3).choose (j + 1) : ℕ) : ℤ)
  have hlt_nat : (j + 2) * ε.den < (j + 1) * (N + j + 3).choose (j + 1) := by
    calc (j + 2) * ε.den
        < (j + 2) * ε.den + 1 := Nat.lt_succ_self _
      _ ≤ N := hN
      _ ≤ (N + j + 3).choose (j + 1) := le_choose_add_three j N
      _ = 1 * (N + j + 3).choose (j + 1) := (Nat.one_mul _).symm
      _ ≤ (j + 1) * (N + j + 3).choose (j + 1) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le j))
  have hlt_int : (((j + 2 : ℕ) : ℤ)) * (ε.den : ℤ) <
      (((j + 1) * (N + j + 3).choose (j + 1) : ℕ) : ℤ) := by
    rw [← Int.natCast_mul]
    exact Int.ofNat_lt.mpr hlt_nat
  have hmul : (((j + 1) * (N + j + 3).choose (j + 1) : ℕ) : ℤ) ≤
      ε.num * (((j + 1) * (N + j + 3).choose (j + 1) : ℕ) : ℤ) := by
    calc (((j + 1) * (N + j + 3).choose (j + 1) : ℕ) : ℤ)
        = (1 : ℤ) * (((j + 1) * (N + j + 3).choose (j + 1) : ℕ) : ℤ) := (Int.one_mul _).symm
      _ ≤ ε.num * (((j + 1) * (N + j + 3).choose (j + 1) : ℕ) : ℤ) :=
        Int.mul_le_mul_of_nonneg_right hεnum (Int.natCast_nonneg _)
  exact Int.lt_of_lt_of_le hlt_int hmul

/-!
### 2. Outer Sum Theorem
-/

def outerTail (j : ℕ) : Frac :=
  ⟨((2 * j + 3 : ℕ) : ℤ), (j + 1) * (j + 2), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩

def threeHalves : Frac :=
  ⟨3, 2, Nat.succ_pos 1⟩

lemma threeHalves_eqv_div : threeHalves ≈ (3 : Frac) / 2 := rfl

lemma innerLimit_eqv_sub (j : ℕ) :
    innerLimit j ≈ outerTail j - outerTail (j + 1) := by
  change (2 : ℤ) * ((((j + 1) * (j + 2)) * ((j + 1 + 1) * (j + 1 + 2)) : ℕ) : ℤ) =
    (((2 * j + 3 : ℕ) : ℤ) * (((j + 1 + 1) * (j + 1 + 2) : ℕ) : ℤ) +
      (-((2 * (j + 1) + 3 : ℕ) : ℤ)) * (((j + 1) * (j + 2) : ℕ) : ℤ)) *
      (((j + 1) * (j + 3) : ℕ) : ℤ)
  simp only [Int.natCast_mul, Int.natCast_add, Int.add_mul, Int.neg_mul]
  apply int_eq_add_neg
  ring

/-- Exact closed form of the `N`-th partial sum of the outer series. -/
lemma partialSum_outer (N : ℕ) :
    partialSum innerLimit N ≈ threeHalves - outerTail N :=
  partialSum_telescope innerLimit outerTail innerLimit_eqv_sub N

/-- **Outer Sum Lemma**: `∑_{j=0}^∞ 2 / ((j + 1) * (j + 3)) = 3 / 2`. -/
lemma hasSeriesSum_outer :
    HasSeriesSum innerLimit threeHalves := by
  intro ε hε
  have hεnum : (1 : ℤ) ≤ ε.num := pos_iff.mp hε
  refine ⟨2 * ε.den, fun N hN => ?_⟩
  have hdiff : partialSum innerLimit N - threeHalves ≈ -outerTail N :=
    eqv_trans
      (sub_congr (partialSum_outer N) (eqv_refl threeHalves))
      (sub_sub_self_eqv threeHalves (outerTail N))
  have habs : (partialSum innerLimit N - threeHalves).abs ≈ outerTail N :=
    eqv_trans (abs_congr hdiff) (abs_neg_of_nonneg (Int.natCast_nonneg (2 * N + 3)))
  apply lt_of_eqv_left habs
  change ((2 * N + 3 : ℕ) : ℤ) * (ε.den : ℤ) < ε.num * (((N + 1) * (N + 2) : ℕ) : ℤ)
  have hlt_nat : (2 * N + 3) * ε.den < (N + 1) * (N + 2) := by
    have h1 : 2 * N + 3 < 2 * (N + 2) := by
      rw [show 2 * (N + 2) = (2 * N + 3) + 1 by ring]
      exact Nat.lt_succ_self _
    have h2 : (2 * N + 3) * ε.den < 2 * (N + 2) * ε.den :=
      Nat.mul_lt_mul_of_pos_right h1 ε.den_pos
    have h3 : 2 * (N + 2) * ε.den = (2 * ε.den) * (N + 2) := by ring
    have h4 : (2 * ε.den) * (N + 2) ≤ N * (N + 2) :=
      Nat.mul_le_mul_right (N + 2) hN
    have h5 : N * (N + 2) ≤ (N + 1) * (N + 2) :=
      Nat.mul_le_mul_right (N + 2) (Nat.le_succ N)
    exact Nat.lt_of_lt_of_le h2 (by rw [h3]; exact Nat.le_trans h4 h5)
  have hlt_int : ((2 * N + 3 : ℕ) : ℤ) * (ε.den : ℤ) < (((N + 1) * (N + 2) : ℕ) : ℤ) := by
    rw [← Int.natCast_mul]
    exact Int.ofNat_lt.mpr hlt_nat
  have hmul : (((N + 1) * (N + 2) : ℕ) : ℤ) ≤ ε.num * (((N + 1) * (N + 2) : ℕ) : ℤ) := by
    calc (((N + 1) * (N + 2) : ℕ) : ℤ)
        = (1 : ℤ) * (((N + 1) * (N + 2) : ℕ) : ℤ) := (Int.one_mul _).symm
      _ ≤ ε.num * (((N + 1) * (N + 2) : ℕ) : ℤ) :=
        Int.mul_le_mul_of_nonneg_right hεnum (Int.natCast_nonneg _)
  exact Int.lt_of_lt_of_le hlt_int hmul

/-- **Double-Series Theorem (Existence & Evaluation)**:
For every `j : ℕ`, the inner series `∑_{i=0}^∞ 1 / C(i + j + 4, j + 2)` converges to `S j`,
and the outer series `∑_{j=0}^∞ S j` converges to `3 / 2`. -/
theorem outer_sum :
    ∃ S : ℕ → Frac,
      (∀ j : ℕ, HasSeriesSum (fun i => (((i + j + 4).choose (j + 2) : Frac)⁻¹)) (S j)) ∧
      HasSeriesSum S ((3 : Frac) / 2) := by
  refine ⟨innerLimit, hasSeriesSum_inner, ?_⟩
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hasSeriesSum_outer ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  have heqv : (partialSum innerLimit N - (3 : Frac) / 2).abs ≈
      (partialSum innerLimit N - threeHalves).abs :=
    abs_congr (sub_congr (eqv_refl _) (eqv_symm threeHalves_eqv_div))
  exact lt_of_eqv_left heqv (hN₀ N hN)

/-- **Double-Series Theorem (Uniqueness)**:
For any function `S` giving the inner sums and any `L` giving the outer sum, `L = 3 / 2`. -/
theorem outer_sum_unique (S : ℕ → Frac) (L : Frac)
    (hS : ∀ j : ℕ, HasSeriesSum (fun i => (((i + j + 4).choose (j + 2) : Frac)⁻¹)) (S j))
    (hL : HasSeriesSum S L) :
    L ≈ (3 : Frac) / 2 := by
  have hSe : ∀ j, innerLimit j ≈ S j := fun j =>
    HasSeriesSum.unique (hasSeriesSum_inner j) (hS j)
  have hS32 : HasSeriesSum S threeHalves :=
    hasSeriesSum_outer.congr hSe
  exact eqv_trans (HasSeriesSum.unique hL hS32) threeHalves_eqv_div

end ReciprocalBinomialConstructive

#print axioms ReciprocalBinomialConstructive.outer_sum
#print axioms ReciprocalBinomialConstructive.outer_sum_unique

end
