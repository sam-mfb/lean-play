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

-- ============================================================
-- Reflexivity and substitution
--   Eq.refl a : a = a       (rfl is the short form)
--   Eq.subst  : a = b → p a → p b       (h ▸ hpa is the short form)
-- ============================================================

section equality

variable (α : Type) (a b c : α)

-- Both sides compute to the same thing

example : (fun x : Nat => x * 2) 5 = 10 := rfl

example (n : Nat) : (n, n + 1).2 = n + 1 := rfl

-- Replace equals with equals. Prove the first one twice: with Eq.subst, then ▸.
-- Use ▸ for the rest of this section. (Eq.subst often needs extra help from you,
-- which is covered under "The implicit predicate" below.)

example (p : α → Prop) (h : a = b) (hpa : p a) : p b := Eq.subst h hpa
example (p : α → Prop) (h : a = b) (hpa : p a) : p b := h ▸ hpa

example (f : Nat → Nat) (m n : Nat) (h : m = n) (hf : f m = 3) : f n = 3 := Eq.subst (motive := fun x => f x = 3) h hf
example (f : Nat → Nat) (m n : Nat) (h : m = n) (hf : f m = 3) : f n = 3 := h ▸ hf

-- Transitivity, without Eq.trans or calc

example (h₁ : a = b) (h₂ : b = c) : a = c := Eq.subst h₂ h₁  
example (h₁ : a = b) (h₂ : b = c) : a = c := h₂ ▸ h₁ 
example (h₁ : a = b) (h₂ : b = c) : a = c := h₁.trans h₂ 

-- These two need substitution and reflexivity together.
-- Do not use Eq.symm or congrArg: you are proving them here.

example (f : α → Nat) (h : a = b) : f a = f b := Eq.subst (motive := fun x => f a = f x ) h (Eq.refl (f a) )
example (f : α → Nat) (h : a = b) : f a = f b := h ▸ Eq.refl (f a) 

example (h : a = b) : b = a := Eq.subst (motive := fun x => x = a) h (Eq.refl a)
example (h : a = b) : b = a := h ▸ Eq.refl a
example (h : a = b) : b = a := h ▸ rfl

end equality

-- ============================================================
-- Calculational proofs
-- For the steps you may use hypotheses, rfl, `by rw [...]`, and:
--   Nat.add_comm a b    : a + b = b + a
--   Nat.mul_comm a b    : a * b = b * a
--   Nat.mul_add a b c   : a * (b + c) = a * b + a * c
--   Nat.lt_succ_self a  : a < a + 1
-- ============================================================

section calculation

variable (a b c d : Nat)

-- The steps are given. Justify each one.

example (h₁ : a = b + 1) (h₂ : b = c) : a = 1 + c :=
  calc
    a = b + 1 := h₁ 
    --_ = c + 1 := h₂ ▸ Eq.refl (b + 1)
    _ = c + 1 := by rw [h₂] 
    _ = 1 + c := Nat.add_comm c 1

-- Write the whole calc yourself.

example (h₁ : a = b) (h₂ : c = b) : a = c := 
  calc
    a = b := h₁ 
    --_ = c := Eq.symm h₂ 
    _ = c := by rw [h₂] 

example : a * (b + c) = c * a + b * a := 
  calc a * (b + c)
  _ = a * b + a * c := Nat.mul_add a b c
  _ = b * a + a * c := Nat.mul_comm b a ▸ rfl
  _ = b * a + c * a := Nat.mul_comm c a ▸ rfl
  _ = c * a + b * a := Nat.add_comm (b * a) (c * a)

example : a * (b + c) = c * a + b * a := 
  calc a * (b + c)
  _ = (b + c) * a := Nat.mul_comm a (b + c) 
  _ = b * a + c * a := Nat.add_mul b c a
  _ = c * a + b *a := Nat.add_comm (b * a) (c * a)

example : a * (b + c) = c * a + b * a := 
  calc a * (b + c)
  _ = (b + c) * a := Nat.mul_comm _ _
  _ = b * a + c * a := Nat.add_mul _ _ _
  _ = c * a + b *a := Nat.add_comm _ _

example : a * (b + c) = c * a + b * a := 
  calc a * (b + c)
  _ = (b + c) * a := Nat.mul_comm ..
  _ = b * a + c * a := Nat.add_mul ..
  _ = c * a + b *a := Nat.add_comm ..

-- Steps can mix =, ≤ and <.

example (h₁ : a ≤ b) (h₂ : b = c) (h₃ : d = c + 1) : a < d := 
  calc a
  _ ≤ b := h₁
  _ = c := h₂ 
  _ < c + 1 := Nat.lt_succ_self c
  _ = d := Eq.symm h₃


-- A calc inside an ∃ proof

example (h₁ : ∃ k, d * k = a) (h₂ : ∃ k, d * k = b) : ∃ k, d * k = a + b := 
  h₁.elim (fun k₁ pdka =>
    h₂.elim (fun k₂ pdkb =>
     Exists.intro (k₁ + k₂) (
     calc d * (k₁ + k₂)
     _ = d * k₁ + d * k₂ := Nat.mul_add ..
     _ = a + d * k₂ := pdka ▸ rfl
     _ = a + b := pdkb ▸ rfl
     )
    )
  )


end calculation

-- ============================================================
-- The implicit predicate in Exists.intro
--   Exists.intro : {p : α → Prop} → (w : α) → p w → ∃ x, p x
-- You supply w and the evidence. Lean has to work out p.
-- ============================================================

section implicit_predicate

variable (g : Nat → Nat → Nat)

-- The book's four examples. ⟨0, hg⟩ proves all of them. Instead, spell out p:
--   Exists.intro (p := fun x => ...) 0 hg

example (hg : g 0 0 = 0) : ∃ x, g x x = x := Exists.intro (p := fun x=> g x x = x ) 0 hg 

example (hg : g 0 0 = 0) : ∃ x, g x 0 = x := Exists.intro (p := fun x => g x 0 = x ) 0 hg

example (hg : g 0 0 = 0) : ∃ x, g 0 0 = x := Exists.intro (p := fun x => g 0 0 = x ) 0 hg

example (hg : g 0 0 = 0) : ∃ x, g x x = 0 := Exists.intro (p := fun x => g x x = 0 ) 0 hg

-- The book's list is not complete. State and prove another ∃ statement that
-- follows from the same 0 and the same hg. How many are there in total?

example (hg: g 0 0 = 0) : ∃ x, g 0 x = x := Exists.intro 0 hg

example (hg: g 0 0 = 0) : ∃ x, g 0 x = 0 := Exists.intro 0 hg

example (hg: g 0 0 = 0) : ∃ x:Nat, g 0 0 = 0 := Exists.intro 0 hg

example (hg: g 0 0 = 0) : ∃ x, g x 0 = 0 := Exists.intro 0 hg

-- Here nothing says which ∃ statement is wanted. Predict what Lean will report,
-- then uncomment the line.

#check fun (hg : g 0 0 = 0) => Exists.intro 0 hg

-- Eq.subst has the same kind of implicit predicate, called `motive`.
-- One h and one hr prove all three. Spell out the motive each time:
--   Eq.subst (motive := fun x => ...) h hr

example (α : Type) (r : α → α → Prop) (a b : α) (h : a = b) (hr : r a a) : r b b :=
  Eq.subst (motive := fun x => r x x) h hr

example (α : Type) (r : α → α → Prop) (a b : α) (h : a = b) (hr : r a a) : r a b := 
  Eq.subst (motive := fun x => r a x) h hr

example (α : Type) (r : α → α → Prop) (a b : α) (h : a = b) (hr : r a a) : r b a := 
  Eq.subst (motive := fun x => r x a) h hr

-- You proved this one with ▸ above. Plain `Eq.subst h hf` fails, because Lean
-- guesses the wrong motive. Supply the right one.

example (f : Nat → Nat) (m n : Nat) (h : m = n) (hf : f m = 3) : f n = 3 := 
  Eq.subst (motive := fun x => f x = 3) h hf

end implicit_predicate

-- ============================================================
-- Unnamed hypotheses
--   this           the most recent unnamed `have`
--   by assumption  find a hypothesis whose type matches the goal
--   ‹p›            find a hypothesis of type p  (type \f< and \f>)
-- ============================================================

section assumptions

variable (p q s : Prop)

-- Use `by assumption` for each half, without mentioning hp or hq.

example (hp : p) (hq : q) : q ∧ p := ⟨ by assumption, by assumption ⟩ 

-- Leave every hypothesis unnamed (fun _ : p => ...) and use ‹ ›.

example : p → q → p := (fun _ : p => fun _ : q => ‹p› )

example : p → (p → q) → (q → s) → s := 
  (fun _ : p => 
    (fun _ : p → q => 
      (fun _ : q → s =>
        ‹q → s› (‹p → q› ‹p›)
      )
    )
  )

-- Use unnamed `have`s and `this`.
--   Nat.le_trans : a ≤ b → b ≤ c → a ≤ c

example (f : Nat → Nat) (h : ∀ x, f x ≤ f (x + 1)) : f 0 ≤ f 3 := 
  have : f 0 ≤ f 1 := h 0
  have : f 0 ≤ f 2 := Nat.le_trans this (h 1)
  Nat.le_trans this (h 2)

-- Here two hypotheses have type Nat, so ‹Nat› has a choice. Exactly one of these
-- is true. Predict which, prove it, and delete the other. Then: why does this
-- ambiguity not matter when the type is a proposition?

-- Answer: Only the second one is true because assumptions go backwards till it finds one that matches? This doesn't matter for propositions because all proofs of a given proposition are equal, i.e., p:Prop, x y:p then x and y are qual. That's not true for other types.

-- example : (fun _x _y : Nat => ‹Nat›) 1 2 = 1 := rfl

example : (fun _x _y : Nat => ‹Nat›) 1 2 = 2 := rfl

end assumptions

-- ============================================================
-- Taking things apart with let, match and fun
--
--   let ⟨w, hw⟩ := h              one constructor (∃, ∧): name the pieces
--   body
--
--   match h with                  any number of constructors, one line for each
--   | Or.inl hp => ...
--   | Or.inr hq => ...
--
--   fun ⟨w, hw⟩ => ...            take the argument apart as it arrives
--
-- Do not use .elim, .left or .right in this section.
-- ============================================================

section patterns

variable (α : Type) (p q : α → Prop) (s t : Prop)

-- let

example (h : s ∧ t) : t ∧ s := 
  let ⟨s, t⟩ := h
  ⟨t, s⟩ 

example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x := 
  let ⟨w, ⟨pw, qw⟩ ⟩ := h
  ⟨w, ⟨qw, pw⟩⟩ 

-- The same statement again, with match

example (h : ∃ x, p x ∧ q x) : ∃ x, q x ∧ p x := 
  match h with 
  | ⟨w, ⟨pw, qw⟩⟩ => ⟨w, ⟨qw, pw⟩⟩ 

-- match with two cases

example (h : s ∨ t) : t ∨ s := 
  match h with 
  | Or.inl hs => Or.inr hs
  | Or.inr ht => Or.inl ht

-- fun with a pattern (you proved this one before with .elim)

example : (∃ x, p x) → ¬ (∀ x, ¬ p x) := 
  (fun ⟨w, pw⟩ => (fun h => h w pw) )

-- You proved these two before with nested .elims. Patterns can be nested, so
-- each one needs only a single match.

example (h : ∃ x, p x ∨ q x) : (∃ x, p x) ∨ (∃ x, q x) := 
  match h with
  | ⟨ w, Or.inl pw⟩ => Or.inl ⟨w, pw⟩ 
  | ⟨ w, Or.inr qw⟩ => Or.inr ⟨w, qw⟩

example (h : (∃ x, p x) ∨ (∃ x, q x)) : ∃ x, p x ∨ q x := 
  match h with
  | Or.inl ⟨w, pw⟩ => ⟨w, Or.inl pw⟩ 
  | Or.inr ⟨w, qw⟩ => ⟨w, Or.inr qw⟩ 

-- The divisibility proof again, with let instead of nested .elims

example (a b d : Nat) (h₁ : ∃ k, d * k = a) (h₂ : ∃ k, d * k = b) :
    ∃ k, d * k = a + b := 
  let ⟨j, pdja⟩ := h₁ 
  let ⟨k, pdkb⟩ := h₂ 
  let jk := j + k
  ⟨ jk, calc d * jk
    _ = d * j + d * k := Nat.mul_add ..
    _ = a + d * k := pdja ▸ rfl
    _ = a + b := pdkb ▸ rfl
  ⟩ 

example (a b d : Nat) (h₁ : ∃ k, d * k = a) (h₂ : ∃ k, d * k = b) :
    ∃ k, d * k = a + b := 
  let ⟨j, pdja⟩ := h₁ 
  let ⟨k, pdkb⟩ := h₂ 
  ⟨ j + k, by rw [Nat.mul_add, pdja, pdkb]⟩ 

-- Here you have to use h₂ before you can get anything out of h₁

example (r : α → α → Prop) (h₁ : ∀ x, p x → ∃ y, r x y) (h₂ : ∃ x, p x) :
    ∃ x y, r x y := 
  let ⟨w, pw⟩ := h₂ 
  let ⟨wy, pwy ⟩ := h₁ w pw 
  ⟨ w, wy, pwy ⟩ 

-- let as a local def: name the witness first, then use the name

example : ∃ f : Nat → Nat, ∀ n, f (f n) = n + 4 := 
  let wf := (fun x => x + 2)
  ⟨ wf, (fun _ => rfl) ⟩ 

end patterns

-- ============================================================
-- byCases
--   Classical.byCases : (p → q) → (¬p → q) → q
--
-- It replaces (em p).elim. You never pass p itself: Lean reads it from the
-- types of the two functions, so annotate them.
--
--   byCases
--     (fun hp : p => ...)
--     (fun hnp : ¬p => ...)
-- ============================================================

section by_cases

open Classical

variable (α : Type) (p : α → Prop) (r s t : Prop)

-- You have proved the first five before with em. Each needs one split.

example (h : s → t) : ¬s ∨ t := 
  byCases
    (fun hs:s => Or.inr (h hs))
    (fun hns:¬s => Or.inl hns)

example (h : ¬(s ∧ t)) : ¬s ∨ ¬t := 
  byCases
    (fun hs: s => 
      Or.inr (fun ht: t =>
        h ⟨ hs, ht ⟩ 
      )
    )
    (fun hns: ¬s => Or.inl hns)

example (h : (s → t) → s) : s := 
  byContradiction (fun hns: ¬s =>
    have hst: s → t := (fun hs => absurd hs hns)
    hns (h hst)
  )

example (h : ∀ x, p x ∨ r) : (∀ x, p x) ∨ r := 
  byCases
    (fun hr: r => Or.inr hr)
    (fun hnr: ¬r => Or.inl
      (fun x => 
        match h x with
        | Or.inr hr => (absurd hr hnr)
        | Or.inl hpx => hpx
      )
    )

-- Use let for the ∃ this time.

example (a : α) (h : r → ∃ x, p x) : ∃ x, r → p x := 
  byCases 
    (fun hr: r => 
      let ⟨w, pw⟩ := h hr 
      ⟨w, fun _ => pw⟩
    )
    (fun hnr: ¬r => 
      ⟨ a, (fun hr: r => absurd hr hnr) ⟩ 
    )

-- New, and harder. It is known as the drinker paradox: in any bar that isn't
-- empty, there is someone such that, if they are drinking, everyone is drinking.
-- You may want byContradiction as well as byCases.

example (a : α) : ∃ x, (p x → ∀ y, p y) := 
  byCases
    (fun allDrinking: ∀ y:α, p y => 
      Exists.intro a (fun ha => allDrinking)
    )
    (fun notAllDrinking: ¬ (∀ y:α, p y) => 
      have someNonDrinker: ∃ x, ¬ p x := byContradiction
        (fun noNonDrinker: ¬ ∃ x, ¬ p x => 
          have allDrinking: ∀ y:α, p y := (fun y =>
            byContradiction (fun nonDrinker: ¬ p y =>
              noNonDrinker ⟨y, nonDrinker⟩ 
            )
          )
          notAllDrinking allDrinking
        )
      let ⟨ patron, notDrinking ⟩ := someNonDrinker
      Exists.intro patron (fun hpx: p patron => absurd hpx notDrinking)
    )

end by_cases
