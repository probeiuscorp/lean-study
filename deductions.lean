namespace Study
namespace Reals

-- inductive List α
--   | nil : List α
--   | cons : α → List α → List α
-- inductive Eq : α → α → Prop
--   | rfl : (a : α) → Eq a a

def converges_to (f : ℝ → ℝ) (x₀ : ℝ) (L : ℝ) := ∀ ε : ℝ, lt zero ε → ∃ δ : ℝ, lt zero ε → ∀ x : ℝ,
  around_zero δ (sub x x₀) → around_zero ε (sub (f x) L)

def converges : (f : ℝ → ℝ) → ∀ x : ℝ, converges_to f x (f x) :=
  sorry
