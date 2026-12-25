-- 4.6

-- 1

variable (α: Type) (p q: α → Prop)
variable (r: Prop)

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

-- note this only works one way because the right side is true vacuously if p x isn't true for all x (when pigs fly -> the sky is green is a true statement) and so it doesn't let you infer the left side

example : (∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x) := 
    (fun h: (∀ x, p x → q x) =>
      (fun hp: (∀ x, p x) =>
        (fun x: α =>
          have hpq := h x
          hpq (hp x)
        )
      )
    )

example: (∀ x, p x) ∨ (∀ x, q x) → (∀ x, p x ∨ q x) :=
  ( fun h: (∀ x, p x) ∨ (∀ x, q x) =>
    (fun x: α =>
      h.elim
        (fun hp: ∀ x, p x =>
          Or.inl (hp x)
        )
        (fun hq: ∀ x, q x =>
          Or.inr (hq x)
        )
    )
  )

-- 2

example: α → ((∀ x : α, r) ↔ r) :=
  (fun a: α =>
  Iff.intro
    (fun h:(∀ _x: α, r) => h a)
    (fun hr: r => fun (_x: α) => hr)
  )

example : (∀ x, p x ∨ r) ↔ (∀ x, p x) ∨ r :=
  Iff.intro
    (fun h: (∀ x, p x ∨ r) =>
      (Classical.em r).elim
      (fun hr: r => Or.inr hr)
      (fun hnr: ¬r => 
        Or.inl (fun x =>
        have hpxr: (p x ∨ r) := h x
        hpxr.elim
          (fun hpx: p x => hpx)
          (fun hr: r => absurd hr hnr)
        )
      )
    )
    (fun h: (∀ x, p x) ∨ r =>
      (fun x => 
      h.elim
        (fun hpx: (∀ x, p x) =>
          Or.inl (hpx x)
        )
        (fun hr: r => Or.inr hr)
      )
    )


example : ( ∀ x, r → p x) ↔ (r → ∀ x, p x) :=
  Iff.intro
    (fun h: (∀ x, r → p x) =>
      (fun hr: r =>
        (fun x => h x hr)
      )
    )
    (fun h: r → ∀ x, p x =>
      (fun x =>
        (fun hr =>
          (h hr) x
        )
      )
    )

-- 3

variable (men: Type) (barber: men)
variable (shaves: men → men → Prop)

example (h: ∀ x:men, shaves barber x ↔ ¬ shaves x x) : False :=
  have h₁ := (h barber).mp
  have h₂ := (h barber).mpr
  have hns : ¬ shaves barber barber := (fun hs: shaves barber barber => (h₁ hs) hs)
  hns (h₂ hns) 

-- 4

-- def even (n: Nat) : Prop := n % 2 = 0
def even (n: Nat) : Prop := ∃ x, x * 2 = n

example : even 4 := Exists.intro 2 (Eq.refl (2*2))
example : even 4 := Exists.intro 2 (Eq.refl 4)
example : even 4 := Exists.intro 2 rfl

def divides (d n: Nat) : Prop := ∃ x, d * x = n

example : divides 4 12 := ⟨ 3, rfl ⟩ 

--def prime (n: Nat) : Prop := ¬ ( (∃ x, (∃ y, y * x = n ∧ (y ≠ 1) ∧  (x ≠ 1))) ∨ n = 1 )

def prime (n: Nat) : Prop := (n > 1) ∧ (∀ x, divides x n → x = n  ∨ x = 1)

example : ¬ prime 1 := fun x => (Nat.lt_irrefl 1) x.left  
example : ¬ prime 4 := fun x => 
  have h := x.right 2
  have p := ⟨ 2, rfl ⟩
  have hp := h p
  hp.elim
    (fun x => nomatch x)
    (fun x => nomatch x)


def infinitely_many_primes : Prop := ∀ x:Nat, (∃ y, y>x ∧ prime y)

def Fermat_prime (n: Nat) : Prop := prime n ∧ (∃ y, (2 ^ 2 ^ y) + 1 = n)

def infinitely_many_Fermat_primes : Prop := ∀ x:Nat, (∃ y, y>x ∧ Fermat_prime y)

def goldbach_conjecture : Prop := ∀ x:Nat, (even x ∧ x > 2) → ∃ (y z:Nat) , prime y ∧ prime z ∧ y + z = x

def goldbach_weak_conjecture : Prop := ∀ x:Nat, (¬ even x) → (x > 5) → ∃ (a b c:Nat) , prime a ∧ prime b ∧ prime c ∧ a + b + c = x

def fermats_last_theorem : Prop := ∀ n:Nat, n > 2 → ¬ ∃ (a b c: Nat),(a > 0 ∧ b > 0 ∧ c > 0) ∧ a ^ n + b ^ n = c ^ n

--5 

section exists_identities

open Classical

variable (α : Type) (p q : α → Prop)
variable (r : Prop)

example : (∃ x : α, r) → r := 
  (fun h =>
    h.elim (fun _w (hw) => hw)
  )

example (a : α) : r → (∃ x : α, r) := 
  (fun h: r =>
    Exists.intro a h
  )

example : (∃ x, p x ∧ r) ↔ (∃ x, p x) ∧ r := 
  Iff.intro
  (fun h: ∃ x, p x ∧ r => 
    h.elim (fun w (hw) =>
    And.intro
    (Exists.intro w hw.left)
    hw.right
    )
  )
  (fun h: (∃ x, p x) ∧ r =>
    have hepx := h.left
    have hr := h.right
    hepx.elim (fun w (hw) => Exists.intro w ⟨ hw, hr ⟩)
  )

example : (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := 
  Iff.intro
    (fun h : ∃ x, p x ∨ q x => h.elim fun w (hw) => 
      hw.elim
        (fun h: p w => Or.inl (Exists.intro w h ))
        (fun h: q w => Or.inr (Exists.intro w h ))
    )
    (fun h => 
      h.elim
        (fun hl => hl.elim fun w (hw) => Exists.intro w (Or.inl hw))
        (fun hr => hr.elim fun w (hw) => Exists.intro w (Or.inr hw))
    )

example : (∀ x, p x) ↔ ¬ (∃ x, ¬ p x) := 
  Iff.intro 
    (fun ha: ∀ x, p x =>
      (fun he: ∃ x, ¬ p x =>
        (he.elim fun w hw => 
          have hp := ha w
          have hnp := hw
          hnp hp
        )
      )
    )
    (fun hne: ¬( ∃ x, ¬ p x) =>
      (fun x:α => 
        (em (p x)).elim
          (fun hpx => hpx)
          (fun hnpx => absurd (Exists.intro x hnpx) hne )
      )
    )


example : (∃ x, p x) ↔ ¬ (∀ x, ¬ p x) := 
  Iff.intro 
    (fun hex => 
      (fun hax: ∀ x, ¬ p x =>
        hex.elim (fun w hw =>
          (hax w) hw
        )
      )
    )
    (fun hnax => 
      (em (∃ x, p x)).elim
      (fun he => he)
      (fun hne => 
        have hax: ∀ x, ¬ p x := 
          (fun x =>
            (fun hpx: p x =>
              hne (Exists.intro x hpx)
            )
          )
        absurd hax hnax
      )
    )

example : (¬ ∃ x, p x) ↔ (∀ x, ¬ p x) := 
  Iff.intro
    (fun hne: ¬ ∃ x, p x => 
      (fun x => 
        (fun hpx: (p x) =>
          hne (Exists.intro x hpx)
        )
      )
    )
    (fun hanp: ∀ x, ¬ p x => 
      (fun hex: ∃ x, p x =>
        hex.elim (fun w pw =>
          have npw := hanp w
          npw pw
        )
      )
    )

example : (¬ ∀ x, p x) ↔ (∃ x, ¬ p x) := 
  Iff.intro
    (fun hna: ¬ ∀ x, p x =>
      byContradiction 
      (fun hne: ¬ ∃ x, ¬ p x => 
        have ha: ∀ x, p x := (fun x =>
          byContradiction
          (fun hnpx: ¬ p x => 
            have he: ∃ x, ¬ p x := (Exists.intro x hnpx)
            hne he
          )
        )
        hna ha
      )
    )
    (fun henp: ∃ x, ¬ p x =>
      (fun ha: ∀ x, p x =>
        henp.elim (fun w pw => pw (ha w) )
      )
    )


example : (∀ x, p x → r) ↔ (∃ x, p x) → r := 
  Iff.intro
    (fun h: ∀ x, p x → r =>
      (fun hepx: ∃ x, p x => 
        hepx.elim (fun w pw =>
          h w pw
        )
      )
    )
    (fun h: (∃ x, p x) → r =>
      (fun x =>
        (fun hpx: p x => h (Exists.intro x hpx))
      )
    )

example (a : α) : (∃ x, p x → r) ↔ (∀ x, p x) → r := 
  Iff.intro
    (fun h: ∃ x, p x → r => 
      (fun ha: ∀ x, p x =>
          h.elim (fun w pw =>
            pw (ha w)
          )
        )
      )
    (fun h: (∀ x, p x) → r => 
      byContradiction (fun hne: ¬ ∃ x, p x → r =>
            have hax: ∀ x, p x := (fun x =>
              byContradiction 
                (fun hnpx => 
                  have he: ∃ x, p x → r := Exists.intro x (fun hpx => absurd hpx hnpx)
                  hne he
                )
            )
        hne (Exists.intro a (fun _hpx: p a => h hax))
      )
    )

example (a : α) : (∃ x, r → p x) ↔ (r → ∃ x, p x) := 
  Iff.intro
  (fun h: ∃ x, r → p x =>
    (fun r =>
      h.elim (fun w pw =>
        Exists.intro w (pw r)
      )
    )
  )
  (fun h: r → ∃ x, p x =>
    (em r).elim
    (fun hr:r => 
      have hepx := h hr
      hepx.elim (fun w pw =>
        Exists.intro w (fun _r:r => pw)
      )
    )
    (fun hnr:¬r => 
      Exists.intro a (fun hr: r => absurd hr hnr)
    )
  )


end exists_identities
