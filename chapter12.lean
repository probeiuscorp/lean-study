def Set (α : Type u) := α → Prop

namespace Set

def mem (x : α) (a : Set α) := a x
infix:50 (priority := high) "∈" => mem

def setext {a b : Set α} (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b :=
  funext (λ x => propext (h x))

def empty : Set α := λ _ => False
notation (priority := high) "∅" => empty

def singleton : α → Set α := λ a => (a = ·)

def inter (a b : Set α) : Set α :=
  λ x => a x ∧ b x
infix:70 " ∩ " => inter

def inter_idemp (a : Set α) : a ∩ a = a :=
  setext λ _ =>
    ⟨ λ ⟨a, _⟩ => a
    , λ a => ⟨a, a⟩
    ⟩
def inter_ident (a : Set α) : a ∩ ∅ = ∅ :=
  setext λ _ =>
    ⟨ λ ⟨_, e⟩ => e
    , λ a => False.elim a
    ⟩

variable (ℝ : Type)

def sup : Set ℝ → ℝ := sorry
