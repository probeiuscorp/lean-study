namespace Intro
section Yet

universe u v

def compose := λ {α β γ : Type} (f : β → γ) (g : α → β) (a : α) => f (g a)

def x1 := compose Nat Nat Nat (1 + _) (_ + 2)
def list := [Int, Int, Int]

def foo := let α := Nat; fun x : α => x + 2
def bar := (λ α => λ x : α => x + x) Nat

def cons : (α : Type) → α -> List α -> List α := sorry
def x2 : Type -> Int := λ _ => 0

def product (α : Type u) (β : α → Type v) (a : α) (b : β a) : (a : α) × β a :=
  ⟨a, b⟩
def dependent : Nat -> Type := Vector Int
def dependent_arg : Nat := 5
def applied := dependent dependent_arg
-- def my_thing := product Nat (λ α => Vector Int α) (Vector Int) dependent_arg
def my_thing := product Nat (λ α => Vector Int α) (Vector Int) dependent_arg

-- This process is elaboration
def ident {α : Type u} (x : α) := x
