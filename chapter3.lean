namespace Real

variable (ℝ : Type) (add : ℝ → ℝ → ℝ) (mul : ℝ → ℝ → ℝ) (zero : ℝ) (one : ℝ)

#eval show Nat from "this"
#eval ("this" : Nat)

variable (p q r : Prop)
variable (hp : p) (hq: q) (hr : r)
example : Int := 1 + 1
example : p ∧ q := ⟨hp, hq⟩
example : p ∧ q ∧ r := ⟨hp, hq, hr⟩

example : p ∨ q := Or.intro_left q hp
example : p ∨ q := Or.intro_right p hq

variable (silly1 : p → q)
variable (silly2 : p → ¬q)
example : False := absurd (silly1 hp) (silly2 hp)

open Classical
def one_equals_one : 1 = 1 := byContradiction (λ one_distinct_from_one =>
  sorry
  )

-- Exercises

def and_commutes : p ∧ q ↔ q ∧ p :=
  ⟨ λ pq => ⟨pq.2, pq.1⟩
  , λ qp => ⟨qp.2, qp.1⟩
  ⟩
def or_commutes : p ∨ q ↔ q ∨ p :=
  ⟨ λ pq => Or.elim pq
    (λ hp => Or.intro_right q hp)
    (λ hq => Or.intro_left p hq)
  , λ qp => Or.elim qp
    (λ hq => Or.intro_right p hq)
    (λ hp => Or.intro_left q hp)
  ⟩
def and_associativity : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) :=
  ⟨ λ pq_r => And.intro pq_r.1.1 (And.intro pq_r.1.2 pq_r.2)
  , λ p_qr => And.intro (And.intro p_qr.1 p_qr.2.1) p_qr.2.2
  ⟩
def or_associativity : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) :=
  ⟨ λ pq_r => Or.elim pq_r
    (λ pq => Or.elim pq
      (λ p => Or.intro_left (q ∨ r) p)
      (λ q => Or.intro_right p (Or.intro_left r q)))
    (λ r => Or.intro_right p (Or.intro_right q r))
  , λ p_qr => Or.elim p_qr
    (λ p => Or.intro_left r (Or.intro_left q p))
    (λ qr => Or.elim qr
      (λ q => Or.intro_left r (Or.intro_right p q))
      (λ r => Or.intro_right (p ∨ q) r))
  ⟩
def and_distributive : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  ⟨ λ p_qr => Or.elim p_qr.2
    (λ hq => Or.inl ⟨p_qr.1, hq⟩)
    (λ hr => Or.inr ⟨p_qr.1, hr⟩)
  , λ pq_pr => Or.elim pq_pr
    (λ pq => ⟨pq.1, Or.inl pq.2⟩)
    (λ pr => ⟨pr.1, Or.inr pr.2⟩)
  ⟩
def or_distributivity : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) :=
  ⟨ λ p_qr => Or.elim p_qr
    (λ p => ⟨Or.inl p, Or.inl p⟩)
    (λ qr => ⟨Or.inr qr.1, Or.inr qr.2⟩)
  , λ pq_pr => Or.elim pq_pr.1
    (λ hp => Or.inl hp)
    (λ hq => Or.elim pq_pr.2
      (λ hp => Or.inl hp)
      (λ hr => Or.inr ⟨hq, hr⟩))
  ⟩

-- example : ¬(p ↔ ¬p) := λ p_iff_notp =>
