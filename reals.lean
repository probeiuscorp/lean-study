namespace Study
namespace Reals

def prop : ∃ x : ℝ, x = x := sorry

example := sorry

def exists_unique := λ α (prop : α → Prop) =>
  Σ' x : α, prop x ∧ (∀ y : α, prop y → x = y)
def mk_assoc := λ α (operator : α → α → α) => ∀ x y z : α,
  operator x (operator y z) = operator (operator x y) z
def mk_comm := λ α (operator : α → α → α) => ∀ x y : α,
  operator x y = operator y x

#check propext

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
def mul_identity : ∀ x : ℝ, zero ≠ x → mul one x = x := sorry
def mul_inverse : ∀ x : ℝ, zero ≠ x → exists_unique ℝ (mul x · = one) := sorry
def distribute : ∀ x y z : ℝ, mul x (add y z) = add (mul x y) (mul x z) := sorry
def lt : ℝ → ℝ → Prop := sorry
def lt_totality : ∀ x y : ℝ, lt x y ∨ lt y x ∨ x = y := sorry
def lt_trans : ∀ x y z : ℝ, lt x y ∧ lt y z → lt x z := sorry
def lt_sum : ∀ x y z : ℝ, lt y z → lt (add x y) (add x z) := sorry
def lt_mul : ∀ x y z : ℝ, lt zero x → lt y z → lt (mul x y) (mul x z) := sorry

def neg := λ x : ℝ => (add_inverse x).1

def zero_is_neg_zero : (add_inverse zero).1 = zero :=
  let ⟨nz, nzpz_is_z, _⟩ := add_inverse zero
  let zpnz_is_nz := add_identity nz
  Eq.trans (Eq.symm zpnz_is_nz) nzpz_is_z

def interval : ℝ → ℝ → ℝ → Prop := λ lower upper x => lt lower x ∧ lt x upper

def abs : ℝ → ℝ := λ x => sorry

def sub : ℝ → ℝ → ℝ := λ x y => add x (neg y)

def converges_to : (f : ℝ → ℝ) → (x₀ : ℝ) → (L : ℝ) → ∀ ε : ℝ, lt zero ε → ∃ δ : ℝ, lt zero ε → ∀ x : ℝ,
  interval (neg δ) δ (sub x x₀)
  → interval (neg ε) ε (sub (f x) L)
  :=
  sorry

def converges : (f : ℝ → ℝ) → ∀ x : ℝ, (converges_to ℝ add zero add_inverse lt) f x (f x) :=
  sorry
