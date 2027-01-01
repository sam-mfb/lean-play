-- Supplementary exercises: basic tactics (TPIL 5.1 and 5.2)
--
-- Work through these in order. Keep the infoview open and, before each tactic,
-- predict what the goal will look like after it.

section tactics

variable (p q r : Prop)
variable (α : Type) (P Q : α → Prop)

-- ============================================================
-- 1. intro and exact
--    intro h    move the left side of → (or the x of a ∀) into the context
--    exact e    finish the goal with the term e
-- ============================================================

example : p → p := by
  intro hp
  exact hp

example : p → q → p := by
  intro hp
  intro hq
  exact hp

example : (p → q) → (q → r) → p → r := by
  intro hpq
  intro hqr
  intro hp
  exact hqr (hpq hp)

example (h : ∀ x, P x → Q x) : (∀ x, P x) → ∀ x, Q x := by
  intro hpx
  intro x
  exact h x (hpx x)

-- ============================================================
-- 2. apply
--    apply f    work backwards: f's conclusion must match the goal, and each
--               argument Lean can't fill in becomes a new goal
-- ============================================================

-- You proved this above with one exact. This time, give each apply and exact
-- just one name, never a compound term. Watch the goal change from r to q to p.

example : (p → q) → (q → r) → p → r := by
  intro hpq hqr hp 
  apply hqr
  apply hpq
  apply hp

-- ¬p means p → False, so intro and apply both work on it.

example : (p → q) → ¬q → ¬p := by
  intro hpq hnq hp
  apply hnq
  apply hpq
  apply hp

example (hp : p) : p ∨ q := by
  apply Or.inl
  exact hp

-- ============================================================
-- 3. More than one goal
--    · tactics              solve the next goal
--    case tag => tactics    solve the goal with that tag
-- ============================================================

example (hp : p) (hq : q) : p ∧ q := by
  apply And.intro
  case left => exact hp
  case right => exact hq

-- Bullets inside bullets

example (hp : p) (hq : q) (hr : r) : (p ∧ q) ∧ r := by
  apply And.intro
  · apply And.intro
    · exact hp
    · exact hq
  · exact hr

-- The same statement with case. Solve the right side first.

example (hp : p) (hq : q) (hr : r) : (p ∧ q) ∧ r := by
  apply And.intro
  case right => exact hr
  case left => 
    apply And.intro
    case right => exact hq
    case left => exact hp

-- Or.elim is a function like any other. How many goals does applying it leave?

example : (p → r) → (q → r) → p ∨ q → r := by
  intro hpr hqr hpq
  apply Or.elim hpq
  case right =>
    intro hq
    apply hqr hq
  case left =>
    intro hp
    apply hpr hp


example : p ∧ q ↔ q ∧ p := by
  apply Iff.intro
  · intro h₁ 
    apply And.intro
    · exact h₁.right
    · exact h₁.left
  · intro h₂
    apply And.intro
    · exact h₂.right
    · exact h₂.left


-- ============================================================
-- 4. intro with patterns
--    intro ⟨hp, hq⟩         take the hypothesis apart as it arrives
--    intro
--    | pattern => tactics   one line for each case
-- ============================================================

example : p ∧ q → q ∧ p := by
  intro ⟨hp, hq⟩ 
  apply And.intro
  · exact hq
  · exact hp

example : (∃ x, P x ∧ Q x) → ∃ x, Q x := by
  intro ⟨ w, ⟨hpw, hqw⟩⟩ 
  apply Exists.intro w
  exact hqw

example : p ∨ q → q ∨ p := by
  intro
  | Or.inl hp => exact Or.inr hp
  | Or.inr hq => exact Or.inl hq

example : (p ∨ q) ∧ r → (p ∧ r) ∨ (q ∧ r) := by
  intro
  | ⟨Or.inl hp, hr⟩ => 
    apply Or.inl
    apply And.intro
    · exact hp
    · exact hr
  | ⟨Or.inr hq, hr⟩ => 
    apply Or.inr
    apply And.intro
    · exact hq
    · exact hr

-- ============================================================
-- 5. assumption, intros, repeat and rfl
--    assumption    finish the goal with any hypothesis that matches
--    intros        intro everything, without choosing names
--    repeat t      keep running t until it fails
--    rfl           finish an equation whose sides compute to the same thing
-- ============================================================

example (n : Nat) : (fun x => x + 1) n = n + 1 := by
  rfl

example : ∀ n : Nat, n + 0 = n := by
  intro n
  rfl

-- From here to the end of this part, start with intros and never use exact.

example : p → q → p := by
  intros
  assumption

-- End this one with repeat.

example : p → q → r → p ∧ q ∧ r := by
  intros
  repeat
  apply And.intro
  repeat assumption

-- Nat.le_trans : a ≤ b → b ≤ c → a ≤ c
-- After apply Nat.le_trans, the infoview shows a ?m. What does it stand for, and
-- what decides its value?

example (a b c d : Nat) : a ≤ b → b ≤ c → c ≤ d → a ≤ d := by
  intros
  repeat
  apply Nat.le_trans
  repeat assumption

-- More practice. As above: use intros or intro, and never use exact.

example : q → p ∨ (q ∨ r) := by
  intros
  apply Or.inr
  apply Or.inl
  assumption

example : p → q → r → (r ∧ p) ∧ q := by
  intros
  apply And.intro
  · apply And.intro
    · assumption
    · assumption
  · assumption

-- Nat.add_le_add : a ≤ b → c ≤ d → a + c ≤ b + d

example (a b c d : Nat) : a ≤ b → c ≤ d → a + c ≤ b + d := by
  intros
  apply Nat.add_le_add 
  · assumption
  · assumption

example (a b c d : Nat) : a ≤ b → c ≤ d → a + c ≤ b + d := by
  apply Nat.add_le_add 

-- Eq.trans : a = b → b = c → a = c
-- Eq.symm  : a = b → b = a

example (a b c : Nat) : a = b → c = b → a = c := by
  intros
  apply Eq.trans
  · assumption
  · apply Eq.symm 
    assumption

-- Try intros and then assumption. It fails. Look at the goal to see why, then
-- fix it by changing only the first line.

example : (p → q) → r → (p → q) := by
  intro _ _
  assumption

-- intros also accepts names, with _ for any you don't need: intros _ _ h
-- Name only the hypothesis you have to mention.

example : p → r → (p → q) → q ∧ r := by
  intros _ _ h
  apply And.intro
  · apply h 
    assumption
  · assumption
  

-- Start this one as you did the last ≤ proof, one step at a time. What does
-- assumption choose for ?m, and why does that leave you stuck?

example (a b c d : Nat) : a ≤ b → a ≤ c → b ≤ d → a ≤ d := by
  -- needed because otherwise assumption chooses a le c f
  intro h _ _
  apply Nat.le_trans h
  assumption

-- ============================================================
-- 6. revert and generalize
--    revert h             the reverse of intro: move h back into the goal
--    generalize e = x     replace the expression e in the goal with a new x
--    generalize h : e = x   the same, but remember it as h : e = x
-- ============================================================

-- Two tactics: revert, then exact with a single name.

example (hpq : p → q) (hp : p) : q := by
  revert hp
  exact hpq

-- Two tactics again. Revert only x, and see what goes with it.

example (h : ∀ y, P y → Q y) (x : α) (hx : P x) : Q x := by
  revert x
  exact h

-- The details of the number don't matter here. Get rid of them.

example (S : Nat → Prop) (h : ∀ n, S n) : S (12 * 34 + 56) := by
  generalize (12 * 34 + 56) = x
  apply h x

-- Start with generalize 3 = x and look at the goal. Why are you stuck? Then
-- start again with the form that remembers, and finish with rw.

example : 3 + 4 = 7 := by
  generalize h : 3 = x
  rw [← h]

-- ============================================================
-- 7. Everything together
--    You have proved most of these as terms. Use whichever tactics you like,
--    but try to give exact and apply only short terms.
-- ============================================================

example : (p → q → r) ↔ (p ∧ q → r) := by
  apply Iff.intro
  · intro h
    intro hpq
    apply h 
    exact hpq.left
    exact hpq.right
  · intro h
    intros 
    apply h 
    apply And.intro
    repeat assumption

example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) := by
  apply Iff.intro
  · intro h
    apply And.intro
    · intro hp
      apply h
      apply Or.inl
      assumption
    · intro hq
      apply h
      apply Or.inr
      assumption
  · intro h
    intro 
    | Or.inl hp => 
      apply h.left 
      assumption
    | Or.inr hq => 
      apply h.right
      assumption

example : ¬(p ∨ q) ↔ ¬p ∧ ¬q := by
  apply Iff.intro
  · intro hnpq
    apply And.intro
    · intro hp
      apply hnpq
      exact Or.inl hp
    · intro hq
      apply hnpq
      exact Or.inr hq
  · intro hnpnq
    intro 
    | Or.inl hp => 
      apply hnpnq.left
      assumption
    | Or.inr hp =>
      apply hnpnq.right
      assumption

example : (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) := by
  sorry

example : (∀ x, P x → r) ↔ ((∃ x, P x) → r) := by
  sorry

-- Classical.byContradiction : (¬p → False) → p

example : (¬∃ x, ¬P x) → ∀ x, P x := by
  sorry

-- ============================================================
-- 8. Names that intros makes up. Leave these until last.
--    rename_i a b       name the most recent unnamed hypotheses
--    by unhygienic      let you use the names Lean made up
-- ============================================================

-- Start with intros, then rename_i, and finish with exact.

example : p → q → q ∧ p := by
  sorry

-- Start with intros, and name only the hypothesis you need. (_ skips one.)

example : p → q → r → q := by
  sorry

-- The first one again, but use the names shown in the infoview. Why would this be
-- a bad habit in a longer proof?

example : p → q → q ∧ p := by unhygienic
  sorry

end tactics
