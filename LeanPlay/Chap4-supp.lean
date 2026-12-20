-- Supplementary exercises: ∃-intro (Exists.intro)
-- Roughly in order of increasing difficulty.

-- Warm-up: concrete numbers

example : ∃ n : Nat, n + 2 = 5 := 
  Exists.intro 3 rfl

example : ∃ n : Nat, n * n = 49 := 
  Exists.intro 7 rfl

-- The evidence comes from a hypothesis

example (p : Nat → Prop) (h : p 5) : ∃ x, p x := 
  Exists.intro 5 h

example (x : Nat) (h : x > 3) : ∃ y, y + 1 < x := 
  Exists.intro 2 h

-- The witness depends on a variable

example (n : Nat) : ∃ m, n + 1 = m := 
  Exists.intro (n + 1) rfl

example : ∀ n : Nat, ∃ k, k * 2 = n * 2 := 
  (fun n: Nat =>
    Exists.intro (n) rfl)

-- Two witnesses

example : ∃ x y : Nat, x + y = 10 ∧ x * y = 21 := 
  Exists.intro 7 (Exists.intro 3 (And.intro rfl rfl))

-- Combining with other rules

example (α : Type) (p q : α → Prop) (h : ∀ x, p x → q x) (a : α) (hpa : p a) :
    ∃ x, q x := 
  Exists.intro a (h a hpa)

example (α : Type) (p q : α → Prop) (a : α) (h : p a ∨ q a) :
    (∃ x, p x) ∨ (∃ x, q x) := 
  h.elim
    (fun hpa: p a => Or.inl (Exists.intro a hpa))
    (fun hqa: q a => Or.inr (Exists.intro a hqa))

-- Unusual witnesses

example : ∃ f : Nat → Nat, ∀ n, f n = n + 1 := 
  Exists.intro (fun x: Nat => x + 1 ) (fun _y:Nat => rfl)

example : ∃ p : Prop, p := Exists.intro (1 = 1) rfl

example : ∃ p : Prop, ¬p := 
  Exists.intro False (fun q => q)



