import Study.Set

namespace Study
namespace Real

def exists_unique := λ α (motive : α → Prop) =>
  Σ' x : α, motive x ∧ (∀ y : α, motive y → x = y)
def mk_assoc := λ α (operator : α → α → α) => ∀ x y z : α,
  operator x (operator y z) = operator (operator x y) z
def mk_comm := λ α (operator : α → α → α) => ∀ x y : α,
  operator x y = operator y x

-- Objective: define this in terms of dedekind cuts some day
-- def zero_is_one : zero = one := sorry
def ℝ : Type := sorry
def add : ℝ → ℝ → ℝ := sorry
def mul : ℝ → ℝ → ℝ := sorry
def zero : ℝ := sorry
def one : ℝ := sorry
def zero_one_distinct : zero ≠ one := sorry
def add_comm : mk_comm ℝ add := sorry
def add_assoc : mk_assoc ℝ add := sorry
def add_identity : ∀ x : ℝ, add zero x = x := sorry
def add_inverse : ∀ x : ℝ, exists_unique ℝ (add x · = zero) := sorry
def mul_comm : mk_comm ℝ mul := sorry
def mul_assoc : mk_assoc ℝ mul := sorry
def mul_identity : ∀ x : ℝ, mul one x = x := sorry
def mul_inverse : ∀ x : ℝ, zero ≠ x → exists_unique ℝ (mul x · = one) := sorry
def distribute : ∀ x y z : ℝ, mul x (add y z) = add (mul x y) (mul x z) := sorry
def lt : ℝ → ℝ → Prop := sorry
def lt_totality : ∀ x y : ℝ,
    lt x y ∧ ¬(lt y x) ∧ ¬(x = y)
  ∨ lt y x ∧ ¬(lt x y) ∧ ¬(x = y)
  ∨ (x = y ∧ ¬(lt x y) ∧ ¬(lt y x)) := sorry
def lt_trans : ∀ {x y z : ℝ}, lt x y → lt y z → lt x z := sorry
def lt_add : ∀ x {y z : ℝ}, lt y z → lt (add x y) (add x z) := sorry
def lt_mul : ∀ x {y z : ℝ}, lt zero x → lt y z → lt (mul x y) (mul x z) := sorry

def lt_addr : ∀ z {x y : ℝ}, lt x y → lt (add x z) (add y z) := sorry
def lte (x : ℝ) (y : ℝ) := x = y ∨ lt x y
def lt_promote : ∀ {x y : ℝ}, lt x y → lte x y := sorry
def lte_add : ∀ x {y z : ℝ}, lte y z → lte (add x y) (add x z) := sorry
def lt_lte_trans : ∀ {x y z : ℝ}, lt x y → lte y z → lt x z := sorry
def lte_lt_trans : ∀ {x y z : ℝ}, lte x y → lt y z → lt x z := sorry
def lte_trans : ∀ {x y z : ℝ}, lte x y → lte y z → lte x z := sorry

def neg := λ x : ℝ => (add_inverse x).1
def neg_uniqueness (x : ℝ) (y₀ : ℝ) (y₁ : ℝ) (y₀_neg : add x y₀ = zero) (y₁_neg : add x y₁ = zero) : y₀ = y₁ :=
  let ⟨_, _, uniqueness⟩ := add_inverse x
  let y₀_is_the_negative := uniqueness y₀ y₀_neg
  let y₁_is_the_negative := uniqueness y₁ y₁_neg
  Eq.trans (y₀_is_the_negative.symm) y₁_is_the_negative

def recip (x : ℝ) (x_nonzero : zero ≠ x) := (mul_inverse x x_nonzero).1
def recip_preserve_pos (x : ℝ) (x_pos : lt zero x) : lt zero (recip x sorry) := sorry
def div (x y : ℝ) (non_zero : zero ≠ y) := mul x ((mul_inverse y non_zero).1)
def sub : ℝ → ℝ → ℝ := λ x y => add x (neg y)
def sub_self (x : ℝ) : sub x x = zero := sorry
def sub_distribute : ∀ x {y z : ℝ}, mul x (sub y z) = sub (mul x y) (mul x z) := sorry

inductive is_nat : ℝ → Prop
  | one_is_nat : is_nat one
  | succ_is_nat : ∀ n : ℝ, is_nat n → is_nat (add one n)
def ℕ : Set ℝ := is_nat
def nat_nonzero {n : ℝ} : n ∈ ℕ → zero ≠ n := sorry
def nat_pos {n : ℝ} : n ∈ ℕ → lt zero n := sorry
def is_integer : ℝ → Prop := λ x ↦ is_nat x ∨ x = zero ∨ is_nat (neg x)
def ℤ : Set ℝ := is_integer
def is_rational : ℝ → Prop := λ x ↦ ∃ n m : ℝ, n ∈ ℤ ∧ (∃ m_is_nat : m ∈ ℕ, div n m (nat_nonzero m_is_nat) = x)
def make_rat (n m : ℝ) (n_is_nat : n ∈ ℤ) (m_is_nat : m ∈ ℕ) : div n m (nat_nonzero m_is_nat) ∈ ℚ := sorry
def ℚ : Set ℝ := is_rational

def zero_is_neg_zero : (add_inverse zero).1 = zero :=
  let ⟨nz, nzpz_is_z, _⟩ := add_inverse zero
  let zpnz_is_nz := add_identity nz
  Eq.trans (Eq.symm zpnz_is_nz) nzpz_is_z

def neg_rev_ord (x y : ℝ) : lt x y ↔ lt (neg y) (neg x) := sorry
def neg_rev_sign (x : ℝ) : lt zero x ↔ lt (neg x) zero :=
  let rev_ord := neg_rev_ord zero x
  ⟨ λ x ↦ zero_is_neg_zero ▸ rev_ord.1 x
  , λ y ↦ rev_ord.2 (Eq.subst zero_is_neg_zero.symm y)
  ⟩

def interval : ℝ → ℝ → ℝ → Prop := λ lower upper x => lt lower x ∧ lt x upper
def around_zero : ℝ → ℝ → Prop := λ upper => interval (neg upper) upper

def is_upper_bound (set : Set ℝ) (x : ℝ) := ∀ y : ℝ, y ∈ set → lt y x
def is_bounded (set : Set ℝ) := ∃ x : ℝ, is_upper_bound set x
def is_least_upper_bound (set : Set ℝ) (M : ℝ) :=
  ∀ m : ℝ, is_upper_bound set m → lt M m
def supremum (set : Set ℝ) := Σ' x : ℝ, is_least_upper_bound set x
def unique_supremum (set : Set ℝ) (x : ℝ) (y: ℝ) : is_least_upper_bound set x → is_least_upper_bound set y → x = y :=
  λ lub_x lub_y ↦ sorry
def sup : (set : Set ℝ) → is_bounded set → supremum set := sorry
