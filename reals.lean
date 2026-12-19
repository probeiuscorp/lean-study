namespace Study
namespace Reals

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
def lt_trans : ∀ x y z : ℝ, lt x y ∧ lt y z → lt x z := sorry
def lt_sum : ∀ x y z : ℝ, lt y z → lt (add x y) (add x z) := sorry
def lt_mul : ∀ x y z : ℝ, lt zero x → lt y z → lt (mul x y) (mul x z) := sorry

inductive IsNat : ℝ → Prop
  | one_is_nat : IsNat one
  | succ_is_nat : ∀ n : ℝ, IsNat n → IsNat (add one n)

-- notation (priority := high)

-- def is_nat (a : ℝ) : Prop := a = zero ∨ ∃ n : ℝ, is_nat n ∧ add one n = a

def neg := λ x : ℝ => (add_inverse x).1

def zero_is_neg_zero : (add_inverse zero).1 = zero :=
  let ⟨nz, nzpz_is_z, _⟩ := add_inverse zero
  let zpnz_is_nz := add_identity nz
  Eq.trans (Eq.symm zpnz_is_nz) nzpz_is_z

def interval : ℝ → ℝ → ℝ → Prop := λ lower upper x => lt lower x ∧ lt x upper
def around_zero : ℝ → ℝ → Prop := λ upper => interval (neg upper) upper

def abs : Eq ℝ ℝ := λ x => sorry

def sub : ℝ → ℝ → ℝ := λ x y => add x (neg y)

def mul_inverse_lt_reverse : ∀ x : ℝ, lt zero x ↔ lt (add_inverse x).1 zero :=
  sorry
def mul_inverse_lt_reverse2 : ∀ x : ℝ, lt x zero ↔ lt zero (add_inverse x).1 :=
  sorry

def mul_neg_antitone : ∀ k x y : ℝ, lt k zero → lt x y → lt (mul k y) (mul k x) :=
  λ k x y k_lt_zero x_lt_y ↦
    let ⟨neg_k, adds_to_zero, _⟩ := add_inverse k
    let reversed := (mul_inverse_lt_reverse2 k).1 k_lt_zero
    let what : (add_inverse k).1 = neg_k := rfl
    let thing := lt_mul (add_inverse k).1 x y reversed
    sorry

def zero_lt_one : lt zero one := Or.elim (lt_totality zero one)
  (λ ⟨zero_is_lesser, _, _⟩ => zero_is_lesser)
  (λ zero_gte => Or.elim zero_gte
    (λ ⟨one_is_lesser, zero_is_not_lesser, _⟩ =>
      let absurd_relation := mul_neg_antitone one one zero one_is_lesser one_is_lesser
      let zero_is_lesser := mul_identity one ▸ mul_identity zero ▸ absurd_relation
      absurd zero_is_lesser zero_is_not_lesser
      )
    (λ ⟨are_equal, _, _⟩ => absurd are_equal zero_one_distinct))
