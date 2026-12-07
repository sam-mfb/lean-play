-- 4.6

-- 1

variable (α: Type) (p q: α → Prop)

example : (∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x) :=
  Iff.intro
    (fun h: (∀  x, p x ∧ q x) =>
      And.intro
      (fun x: α => 
         (h x).left
      )
      (fun x: α =>
        (h x).right
      )
    )
    (fun h: (∀ x, p x) ∧ (∀ x, q x) =>
      (fun x: α =>
        And.intro
          (h.left x)
          (h.right x)
      )
    )
