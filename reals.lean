namespace Study
namespace Reals

variable (ℝ : Type)
variable (add : ℝ → ℝ → ℝ) (mul : ℝ → ℝ → ℝ)
variable (zero : ℝ) (one : ℝ)
variable (zero_one_distinct : zero ≠ one)
variable (add_comm : ∀ x y : ℝ, add x y = add y x)
variable (add_assoc : ∀ x y z : ℝ, add x (add y z) = add (add x y) z)
variable (add_identity : ∀ x : ℝ, add zero x = x)
variable (add_inverse : ∀x : ℝ, Σ' y : ℝ, add x y = zero)
variable (mul_identity : ∀ x : ℝ, zero ≠ x → mul one x = x)
variable (mul_inverse : ∀x : ℝ, zero ≠ x → Σ' y : ℝ, mul x y = one)

def zero_is_neg_zero : (add_inverse zero).1 = zero :=
  let ⟨nz, nzpz_is_z⟩ := add_inverse zero
  let zpnz_is_nz := add_identity nz
  Eq.trans (Eq.symm zpnz_is_nz) nzpz_is_z
