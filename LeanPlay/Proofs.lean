open Classical

-- Commutativity

-- Commutativity of ∧
example (p q: Prop) : p ∧ q ↔ q ∧ p := 
  Iff.intro
    (fun h: p ∧ q =>
      And.intro (h.right) (h.left)
    )
    (fun h: q ∧ p =>
      ⟨ (h.right), (h.left) ⟩
    )


-- Commutativity of ∨
example : ∀ (p q: Prop), (p ∨ q ↔ q ∨ p) := 
  fun p q => 
    Iff.intro
      (fun h: p ∨ q => h.elim (fun hp:p=>Or.inr hp) (fun hq:q=>Or.inl hq))
      (fun h: q ∨ p => h.elim (fun hq:q=> Or.inr hq) (fun hp:p=>Or.inl hp))

-- Associativity

-- Associativity of ∧
example (p q r: Prop) : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) :=
  Iff.intro 
    (fun h:(p ∧ q) ∧ r =>
      ⟨ h.left.left, ⟨ h.left.right, h.right ⟩ ⟩ )
    (fun h: p ∧ (q ∧ r) =>
      ⟨ ⟨ h.left, h.right.left ⟩, h.right.right ⟩ )

-- Associativity of ∨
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

-- Exportation (currying)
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


-- De Morgan's law for ∨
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

-- De Morgan's law for ∧ (constructive direction)
example (p q: Prop) : ¬p ∨ ¬q → ¬(p ∧ q) :=
  (fun hnpnq => (fun hpq => hnpnq.elim (· hpq.left ) (· hpq.right )))

-- Law of non-contradiction
example : ¬(p ∧ ¬p) := (fun hpnp => hpnp.right hpnp.left)

example (p q: Prop) : p ∧ ¬q → ¬(p → q) := 
  (fun hpnq: p ∧ ¬q => (fun hpq: p → q => hpnq.right (hpq hpnq.left)) )


-- Ex falso quodlibet (principle of explosion)
example (p q: Prop) : ¬p → (p → q) := 
  (fun hnp: ¬p => (fun hp:p => (absurd hp hnp)) )

-- Material implication (constructive direction)
example (p q: Prop) : ¬p ∨ q → (p → q) :=
  (fun hnpq: ¬p ∨ q => (fun hp:p => 
    hnpq.elim
      (fun hnp:¬p => (absurd hp hnp))
      (fun hnq:q => hnq)
  )
  )

-- Identity law for ∨
example (p:Prop) : p ∨ False ↔ p :=
  Iff.intro 
    (fun hpf: p ∨ False => hpf.elim (·) (False.elim))
    (fun hp: p => Or.inl hp)

-- Domination (annihilation) law for ∧
example (p: Prop) : p ∧ False ↔ False :=
  Iff.intro
    (fun hpf: p ∧ False => hpf.right)
    (fun hf: False => hf.elim)

example (p: Prop): ¬(p ↔ ¬p) :=
  (fun hiffp => 
    have hnp:¬p := (fun hp:p => hiffp.mp hp hp)
    hnp (hiffp.mpr hnp)
  )

-- Contraposition (constructive direction)
example : (p → q) → (¬q → ¬p) := 
  (fun hpq: p → q => (fun hnq: ¬q =>
    (fun hp:p => hnq (hpq hp) )
  ) 
  )

-- Classical logic

example (p r s: Prop) : (p → r ∨ s) → ((p → r) ∨ (p → s)) := 
  (fun hprs: p → r ∨ s =>
    have hrnr := em r      
    hrnr.elim
      (fun hr:r => Or.inl (fun _hp:p => hr))
      (fun hnr:¬r => Or.inr (fun hp:p =>
        have hrs: r ∨ s := hprs hp
        show s from
          hrs.elim 
            (fun hr:r => absurd hr hnr)
            (fun hs:s => hs)
      )
      )
  )

-- De Morgan's law for ∧ (classical direction)
example (p q: Prop) : ¬(p ∧ q) → ¬p ∨ ¬q :=
  (fun hnpq: ¬(p ∧ q) =>
    (em p).elim
    (fun hp: p =>
      Or.inr (fun hq: q => hnpq (And.intro hp hq))
    )
    (fun hnp: ¬p => Or.inl hnp)
  )

example (p q: Prop) : ¬(p → q) → p ∧ ¬q :=
  (fun hnpq : ¬(p → q) =>
    (em p).elim
    (fun hp: p => 
      suffices hnq: ¬q from And.intro hp hnq
      (fun hq:q => hnpq (fun _:p=>hq) ) )
    (fun hnp: ¬p => 
      have hpq:p → q := (fun hp:p => absurd hp hnp )
      absurd hpq hnpq
    )
  )

-- constructive only version

example : ¬(p → q) → ¬¬p ∧ ¬q :=
  (fun hnpq: ¬(p → q) =>
    have hnnp:¬¬p := (fun hnp: ¬p => 
      have hpq: p → q := (fun hp:p => absurd hp hnp )
      hnpq hpq
    )
    have hnq:¬q := (fun hq:q => 
      hnpq (fun _hp:p => hq))
    ⟨ hnnp, hnq ⟩ 
  )

--

-- Contraposition (classical direction)
example (p q: Prop) : (¬q → ¬p) → (p → q) :=
  (fun hnqnp : ¬q → ¬p =>
    (fun hp: p =>
      (em q).elim
      (fun hq: q => hq)
      (fun hnq: ¬q => absurd hp (hnqnp hnq) )
    )
  )

-- Law of excluded middle
example : p ∨ ¬p := em p

-- Peirce's law
example : (((p → q) → p) → p) := 
  (fun hpqp: ((p → q) → p) =>
    (em p).elim
    (fun hp:p => hp)
    (fun hnp:¬p =>
      have hpq: p → q := 
        (fun hp: p => absurd hp hnp)
      absurd  (hpqp hpq) hnp
    )
  )

-- Remaining exercises

-- Distributivity of ∧ over ∨
example (p q r: Prop) : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := 
  Iff.intro
    (fun hpqr: p ∧ (q ∨ r) => 
      show (p ∧ q) ∨ (p ∧ r) from 
        have hp: p := hpqr.left
        hpqr.right.elim
          (fun hq:q => Or.inl ⟨ hp, hq ⟩)
          (fun hr:r => Or.inr ⟨ hp, hr⟩)

    )
    (fun hpqpr: (p ∧ q) ∨ (p ∧ r) =>
      show p ∧ (q ∨ r) from 
        hpqpr.elim
          (fun hpq: p ∧ q => ⟨ hpq.left, (Or.inl hpq.right) ⟩)
          (fun hpq: p ∧ r => ⟨ hpq.left, (Or.inr hpq.right) ⟩)
    )
    

-- Distributivity of ∨ over ∧
example (p q r: Prop) : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) := 
  Iff.intro
    (fun hpqr: p ∨ (q ∧ r) =>
      hpqr.elim
        (fun hp:p => ⟨ Or.inl hp, Or.inl hp ⟩)
        (fun hqr: q ∧ r => ⟨ Or.inr hqr.left, Or.inr hqr.right ⟩)
    )
    (fun hpqpr: (p ∨ q) ∧ (p ∨ r) =>
      have hpq: p ∨ q := hpqpr.left
      have hpr: p ∨ r := hpqpr.right
      hpq.elim
        (fun hp:p => Or.inl hp)
        (fun hq:q => 
          hpr.elim
            (fun hp:p => Or.inl hp)
            (fun hr:r => Or.inr ⟨ hq, hr ⟩)
        )
    )

-- Material implication (classical direction)
example (p q: Prop) : (p → q) → (¬p ∨ q) := 
  (fun hpq: p → q => 
    (em p).elim
    (fun hp:p => Or.inr (hpq hp))
    (fun hnp:¬p => Or.inl hnp)
  )
