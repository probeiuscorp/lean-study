import Study.Real
open Study.Real

namespace Study
namespace Theorems

section Algebra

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

section

def archimedean_property : ∀ n : ℝ, ∃ N : ℝ, n ∈ ℕ → N ∈ ℕ → lt n N := sorry
def rational_density : ∀ n m, n ∈ ℚ → m ∈ ℚ → ∃ r, (r ∈ ℚ ∧ lt n r ∧ lt r m) := sorry

section Limits

def converges_to (f : ℝ → ℝ) (x₀ : ℝ) (L : ℝ) := ∀ ε : ℝ, lt zero ε → ∃ δ : ℝ, lt zero ε → ∀ x : ℝ,
  around_zero δ (sub x x₀) → around_zero ε (sub (f x) L)

def converges : (f : ℝ → ℝ) → ∀ x : ℝ, converges_to f x (f x) :=
  sorry
