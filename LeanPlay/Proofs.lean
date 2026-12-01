-- Commutativity

example (p q: Prop) : p ∧ q ↔ q ∧ p := 
  Iff.intro
    (fun h: p ∧ q =>
      And.intro (h.right) (h.left)
      )
    (fun h: q ∧ p =>
      ⟨ (h.right), (h.left) ⟩
      )


example : ∀ (p q: Prop), (p ∨ q ↔ q ∨ p) := 
  fun p q => 
  Iff.intro
  (fun h: p ∨ q => h.elim (fun hp:p=>Or.inr hp) (fun hq:q=>Or.inl hq))
  (fun h: q ∨ p => h.elim (fun hq:q=> Or.inr hq) (fun hp:p=>Or.inl hp))

-- Associativity

example (p q r: Prop) : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) :=
  Iff.intro 
  (fun h:(p ∧ q) ∧ r =>
    ⟨ h.left.left, ⟨ h.left.right, h.right ⟩ ⟩ )
  (fun h: p ∧ (q ∧ r) =>
  ⟨ ⟨ h.left, h.right.left ⟩, h.right.right ⟩ )

example (p q r) : p ∨ (q ∨ r) ↔ (p ∨ q) ∨ r :=
  Iff.intro
  (fun h: p ∨ (q ∨ r) =>
    h.elim 
    (fun hp:p => Or.inl (Or.inl hp))
    (fun hqr: q ∨ r => hqr.elim
      (fun hq:q => Or.inl (Or.inr hq))
      (fun hr:r => Or.inr hr)
      )
      )
   (fun h: (p ∨ q) ∨ r =>
     h.elim
     (fun hpq: p ∨ q => hpq.elim
       (fun hp: p => Or.inl hp)
       (fun hq: q => Or.inr (Or.inl hq) ) 
       )
     (fun hr: r => Or.inr (Or.inr hr) )
     )

-- Other constructive properties

example (p q r: Prop) : (p → (q → r)) ↔ (p ∧ q → r) := 
  Iff.intro
  (fun hpqr: p → (q → r) => (fun hpq: (p ∧ q) => 
    have hqr := hpqr hpq.left
    show r from hqr hpq.right
  ))
  (fun hpqr: (p ∧ q → r) => (
    fun hp:p => (fun hq:q => hpqr ⟨hp,hq⟩)
  )
  )

example : ((p ∨ q) → r) ↔ ((p → r) ∧ (q → r)) :=
  Iff.intro
  (fun hpqr: (p ∨ q) → r => And.intro 
    (fun hp: p => hpqr (Or.inl hp ) )
    (fun hq: q => hpqr (Or.inr hq ) )
  )
  (fun hprqr: ((p → r) ∧ (q → r)) => 
    (fun hpq: ((p ∨ q)) => hpq.elim
    (fun hp:p => hprqr.left hp)
    (fun hq:q => hprqr.right hq)
    )
    )
    

example : ¬(p ∨ q) ↔ ¬p ∧ ¬q := 
  Iff.intro
  (fun hnpq: ¬(p ∨ q) =>
    (⟨(fun hp:p=>hnpq (Or.inl hp)),(fun hq:q=>hnpq (Or.inr hq)) ⟩: ¬p ∧ ¬q))
   (fun hnpnq: ¬p ∧ ¬q =>
     (fun hpq: (p ∨ q) => 
     hpq.elim 
     (fun hp:p=>hnpnq.left hp) 
     (fun hq:q=>hnpnq.right hq))
   )

example (p q: Prop) : ¬p ∨ ¬q → ¬(p ∧ q) :=
  (fun hnpnq => (fun hpq => hnpnq.elim (· hpq.left ) (· hpq.right )))

example : ¬(p ∧ ¬p) := (fun hpnp => hpnp.right hpnp.left)


