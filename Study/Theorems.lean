import Study.Real
open Study.Real

namespace Study
namespace Theorems

def subst.{u} {α : Sort u} {a b : α} (motive : α → Prop) (eq : a = b) (prop: motive a) : motive b
  := Eq.subst eq prop

section Algebra

def sub_is_add {a b : ℝ} : sub a b = add a (neg b) := rfl
def cancel_subl {a b : ℝ} : add a (sub b a) = b :=
  let th1 := Eq.refl b
  let th2 := (add_identity b).trans th1
  let th3 := (add_inverse a).2.1 ▸ th2
  let th4 := add_assoc _ _ _ ▸ th3
  let th5 := sub_is_add ▸ add_comm _ b ▸ th4
  th5
def cancel_subr {a b : ℝ} : add (sub b a) a = b := add_comm _ _ ▸ cancel_subl

-- lt (add (mul n x₀) one) (add (mul n x₀) (sub (mul n x₂) (mul n x₀)))

def gt_diff_pos (x : ℝ) (y : ℝ) (x_lt_y : lt x y) : lt zero (sub y x)
  := sorry

def mul_inverse_lt_reverse : ∀ x : ℝ, lt zero x ↔ lt (add_inverse x).1 zero :=
  sorry
def mul_inverse_lt_reverse2 : ∀ x : ℝ, lt x zero ↔ lt zero (add_inverse x).1 :=
  sorry

def mul_neg_antitone : ∀ k x y : ℝ, lt k zero → lt x y → lt (mul k y) (mul k x) :=
  λ k x y k_lt_zero x_lt_y ↦
    let ⟨neg_k, adds_to_zero, _⟩ := add_inverse k
    let reversed := (mul_inverse_lt_reverse2 k).1 k_lt_zero
    let what : (add_inverse k).1 = neg_k := rfl
    let thing := lt_mul (add_inverse k).1 reversed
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

def succ_is_greater (n : ℝ) : lt n (add one n) :=
  subst (lt · (add one n)) (add_identity n) (lt_addr n zero_lt_one)

section Sequences

def archimedean_property : ∀ n : ℝ, n ∈ ℕ → ∃ N : ℝ, N ∈ ℕ ∧ lt n N :=
  λ n n_is_nat ↦
    let np1 := add one n
    let succ_is_nat := is_nat.succ_is_nat n n_is_nat
    Exists.intro np1 ⟨succ_is_nat, succ_is_greater n⟩

def prop3 (x : ℝ) (y : ℝ) (x_pos : lt zero x) : ∃ n, n ∈ ℕ ∧ lt y (mul n x)
  := sorry

def int_squeeze (x : ℝ) : ∃ m : ℝ, m ∈ ℤ ∧ lte (sub m one) x ∧ lt x m := sorry

def rational_density_in_reals : ∀ x₀ x₂ : ℝ, (lt x₀ x₂) → ∃ x₁, (x₁ ∈ ℚ ∧ lt x₀ x₁ ∧ lt x₁ x₂) :=
  λ x₀ x₂ x₀_lt_x₂ ↦
    let diff := sub x₂ x₀
    let diff_is_pos := gt_diff_pos x₀ x₂ x₀_lt_x₂
    Exists.elim (prop3 diff one diff_is_pos) (λ n ⟨n_is_nat, one_lt_nymx⟩ ↦
      let step0 : mul n diff = sub (mul n x₂) (mul n x₀) := sub_distribute n
      let step1 := step0 ▸ one_lt_nymx
      let step2 := lt_add (mul n x₀) step1
      let nx₀p1_lt_nx₂ := @cancel_subl (mul n x₀) (mul n x₂) ▸ step2
      Exists.elim (int_squeeze (mul n x₀)) (λ m ⟨m_is_int, m_lte, nx₀_lt_m⟩ ↦
        let m_lte_nx₀p1 : lte m (add (mul n x₀) one)
          := add_comm _ _ ▸ @cancel_subl one m ▸ lte_add one m_lte
        let m_lt_nx₂ := lte_lt_trans m_lte_nx₀p1 nx₀p1_lt_nx₂

        let rn := recip n (nat_nonzero n_is_nat)
        let rn_pos := recip_preserve_pos n (nat_pos n_is_nat)
        let x₁ := div m n (nat_nonzero n_is_nat)
        let x₁_is_mrn : mul m rn = x₁ := rfl

        -- Can this and the following proof be consolidated? `▸' seems to not play nice with functional principles
        let x₀_mdn_start := lt_mul rn rn_pos nx₀_lt_m
        let nx₀dn_lt_mdn :=  mul_comm _ n ▸ mul_assoc _ _ _ ▸ x₀_mdn_start
        let x₀_lt_x₁ : lt x₀ x₁
          := x₁_is_mrn ▸ mul_comm rn m ▸ mul_identity x₀ ▸ (mul_inverse n (nat_nonzero n_is_nat)).2.1 ▸ nx₀dn_lt_mdn

        let x₂_mdn_start := lt_mul rn rn_pos m_lt_nx₂
        let mdn_lt_nx₂dn := mul_comm _ n ▸ mul_assoc _ _ _ ▸ x₂_mdn_start
        let x₁_lt_x₂ : lt x₁ x₂
          := x₁_is_mrn ▸ mul_comm rn m ▸ mul_identity x₂ ▸ (mul_inverse n (nat_nonzero n_is_nat)).2.1 ▸ mdn_lt_nx₂dn

        let x₁_is_rat : x₁ ∈ ℚ := Exists.intro m (Exists.intro n ⟨m_is_int, Exists.intro n_is_nat rfl⟩)
        Exists.intro x₁ ⟨x₁_is_rat, x₀_lt_x₁, x₁_lt_x₂⟩
      ))
def rational_density : ∀ x₀ x₂, x₀ ∈ ℚ → x₂ ∈ ℚ → (lt x₀ x₂) → ∃ x₁, (x₁ ∈ ℚ ∧ lt x₀ x₁ ∧ lt x₁ x₂)
  := λ x₀ x₂ _ _ x₀_lt_x₂ ↦ rational_density_in_reals x₀ x₂ x₀_lt_x₂

section Topology

section Limits

def converges_to (f : ℝ → ℝ) (x₀ : ℝ) (L : ℝ) := ∀ ε : ℝ, lt zero ε → ∃ δ : ℝ, lt zero δ → ∀ x : ℝ,
  around_zero δ (sub x x₀) → around_zero ε (sub (f x) L)

def continuous (f : ℝ → ℝ) := ∀ x : ℝ, converges_to f x (f x)

def const {α : Type} (x _ : α) := x

def constant_converges_to (x₀ : ℝ) (y₀ : ℝ) : converges_to (const y₀) x₀ y₀ :=
  λ ε ε_pos ↦
    let δ := one
    Exists.intro δ (λ _ x _ ↦
      let y_is_y₀ : y₀ = (const y₀) x := rfl
      let zero_is_diff := subst (zero = sub · y₀) y_is_y₀ (sub_self y₀).symm
      let diff_above_bound := zero_is_diff ▸ (neg_rev_sign ε).1 (ε_pos)
      let diff_below_bound := zero_is_diff ▸ ε_pos
      ⟨diff_above_bound, diff_below_bound⟩
    )
def constant_continuous (y₀ : ℝ) : continuous (const y₀) :=
  λ x ↦ constant_converges_to x y₀
