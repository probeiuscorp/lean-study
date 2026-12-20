
variable (One : Type) (are_ones_same : One -> One -> Prop)
variable (ones_are_same : ∀ x : One, are_ones_same x x)
variable (x1: One) (x2: One)

def is_same := ones_are_same x1

-- question: struggling to understand end of section 4.1

-- def fix : (α : Type) → (α → α) → α :=
--   λ f => f (fix f)

example : 1 = 1 := Eq.refl 1
example (α : Type) (a b : α) (p : α → Prop)
  (h1 : a = b) (h2 : p a) : p b :=
    h1 ▸ h2

-- Exists.intro <this thing satisfies it> <this is why>
example : ∃ x : Nat, x = x := Exists.intro 0 (Eq.refl 0)

-- What's difference between Constructive and Classical? One doesn't have LEM,
-- but there's also differences in 'strength' of conjunctions cf. ch4§4

-- Exercises

def const : {α β : Type} → β → (α → β) := λ b _ => b

def map_exists : {motive1 motive2 : α -> Prop} → (motive1 a → motive2 a) → (∃ x, motive1 x) → (∃ x, motive2 x) := sorry

variable (α : Type) (p q : α → Prop)
variable (r : Prop)
example : (∃ x : α, r) → r :=
  λ hx => Exists.elim hx (λ _ b => b)
example (a : α) : r → (∃ x : α, r) :=
  λ ha => Exists.intro a ha
example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r :=
  ⟨ λ he => Exists.elim he (λ x hpx =>
    ⟨ Exists.intro x hpx.1
    , hpx.2
    ⟩)
  -- I can't figure out how to use map_exists here
  , λ ⟨epx, hr⟩ => Exists.elim epx (λ x px =>
    Exists.intro x ⟨px, hr⟩)
  ⟩

def universal_and_distribute : (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) :=
  ⟨ λ epq =>
    ⟨ λ pq => (epq pq).1
    , λ pq => (epq pq).2
    ⟩
  , λ ⟨ a, b ⟩ => λ epq => ⟨a epq, b epq⟩
  ⟩
def universal_implication_hom : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) :=
  λ epq ep hx => epq hx (ep hx)
def univerisal_or_hom : (∀ x, p x) ∨ (∀ x, q x) → (∀ x, p x ∨ q x) :=
  λ epx_eqx hx => Or.elim epx_eqx
    (λ epx => Or.inl (epx hx))
    (λ eqx => Or.inr (eqx hx))
example : α → ((∀ x : α, r) ↔ r) := λ a =>
  ⟨ λ er => er a
  , λ hr _ => hr
  ⟩
example : (∀ x, p x ∨ r) ↔ (∀ x, p x) ∨ r :=
  ⟨ λ e_pr => sorry
  , λ ep_r => Or.elim ep_r
    (λ epx hx => Or.inl (epx hx))
    (λ r hx => Or.inr r)
  ⟩
example : (∀ x, r → p x) ↔ (r → ∀ x, p x) :=
  ⟨ λ erp hr hx => (erp hx) hr
  , λ repx hx hr => (repx hr) hx
  ⟩

variable (men : Type) (barber : men)
variable (shaves : men → men → Prop)

-- Good thing to work through together
example (h : ∀ x : men, shaves barber x ↔ ¬ shaves x x) : False :=
  sorry

inductive ℕ where
  | Z : ℕ
  | S : ℕ → ℕ

variable (gt : ℕ → ℕ → Prop)
-- def gt : ℕ → ℕ → Prop := λ n m => match n, m with
--   | ℕ.S n1, ℕ.S m1 => gt n1 m1
--   | ℕ.S _, ℕ.Z => True
--   | ℕ.Z, ℕ.S _ => False
--   | ℕ.Z, ℕ.Z => False
variable (succ_is_gt : (n : ℕ) → gt (ℕ.S n) n)

def nats_unbounded : ∀ n : ℕ, ∃ m : ℕ, gt m n := λ n =>
  let m := ℕ.S n
  Exists.intro m (succ_is_gt n)
