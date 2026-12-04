namespace Study
namespace Reals

def exists_unique := λ α (prop : α → Prop) => (∃ x : α, prop x) ∧ (∀x: α, ∀y : α, prop x ∧ prop y → x = y)

variable (ℝ : Type)
variable (add : ℝ → ℝ → ℝ) (mul : ℝ → ℝ → ℝ)
variable (zero : ℝ) (one : ℝ)
variable (zero_one_distinct : zero ≠ one)
variable (add_comm : ∀ x y : ℝ, add x y = add y x)
variable (add_assoc : ∀ x y z : ℝ, add x (add y z) = add (add x y) z)
variable (add_identity : ∀ x : ℝ, add zero x = x)
variable (add_inverse : ∀x : ℝ, exists_unique ℝ (λy => add x y = zero))
variable (mul_identity : ∀ x : ℝ, zero ≠ x → mul one x = x)
variable (mul_inverse : ∀x : ℝ, zero ≠ x → exists_unique ℝ (λy => mul x y = one))

def neg : (x: ℝ) → (⟨y, add x y = zero⟩ : ℝ × Prop)
  := sorry

def two := add one one
def existence_of_one_recip := (mul_inverse one zero_one_distinct).1
example := match existence_of_one_recip with
  | ⟨w, hw⟩ => sorry
-- def one_recip := Exists.elim ((mul_inverse one zero_one_distinct).1) (λ y hp => sorry)

#check existence_of_one_recip
#check exists_unique

example : (x : ℝ) → (y : ℝ) → add x y = add y x :=
  λ x y => add_comm x y

def negative_hom_sum := ∀ x y : ℝ,
