namespace Study

inductive ℕ
  | zero : ℕ
  | succ : ℕ → ℕ
def add (x y : ℕ) : ℕ :=
  match x with
    | ℕ.zero => y
    | ℕ.succ x' => ℕ.succ (add x' y)

inductive List α
  | nil : List α
  | cons : α → List α → List α

def list_append (xs : List α) (ys : List α) : List α :=
  match xs with
    | List.nil => ys
    | List.cons x xs => List.cons x (list_append xs ys)

def length : List α → ℕ :=
  λ list => match list with
    | List.nil => ℕ.zero
    | List.cons _ xs => ℕ.succ (length xs)

def cons_len (a : α) (xs : List α) (xs_len : length xs = n) : length (List.cons a xs) = (ℕ.succ n) := desired_result
  where
    greater := List.cons a xs
    length_of := length greater
    desired_result := sorry

example (xs ys : List α) (xs_len : length xs = n) (ys_len : length ys = m) : length (list_append xs ys) = (add n m) := desired_result
  where
    desired_result := sorry

def transitive_list (prop : α → α → Prop) (list : List α) : Prop :=
  match list with
    | List.cons x xs => sorry
    | List.nil => sorry

inductive Vec (α : Type u) : ℕ → Type u
  | nil : Vec α zero
  | cons : α → Vec α (n : ℕ) → Vec α (ℕ.succ n)
