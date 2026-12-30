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
  sorry

-- Bullets inside bullets

example (hp : p) (hq : q) (hr : r) : (p ∧ q) ∧ r := by
  sorry

-- The same statement with case. Solve the right side first.

example (hp : p) (hq : q) (hr : r) : (p ∧ q) ∧ r := by
  sorry

-- Or.elim is a function like any other. How many goals does applying it leave?

example : (p → r) → (q → r) → p ∨ q → r := by
  sorry

example : p ∧ q ↔ q ∧ p := by
  sorry

-- ============================================================
-- 4. intro with patterns
--    intro ⟨hp, hq⟩         take the hypothesis apart as it arrives
--    intro
--    | pattern => tactics   one line for each case
-- ============================================================

example : p ∧ q → q ∧ p := by
  sorry

example : (∃ x, P x ∧ Q x) → ∃ x, Q x := by
  sorry

example : p ∨ q → q ∨ p := by
  sorry

example : (p ∨ q) ∧ r → (p ∧ r) ∨ (q ∧ r) := by
  sorry

-- ============================================================
-- 5. assumption, intros, repeat and rfl
--    assumption    finish the goal with any hypothesis that matches
--    intros        intro everything, without choosing names
--    repeat t      keep running t until it fails
--    rfl           finish an equation whose sides compute to the same thing
-- ============================================================

example (n : Nat) : (fun x => x + 1) n = n + 1 := by
  sorry

example : ∀ n : Nat, n + 0 = n := by
  sorry

-- From here to the end of this part, start with intros and never use exact.

example : p → q → p := by
  sorry

-- End this one with repeat.

example : p → q → r → p ∧ q ∧ r := by
  sorry

-- Nat.le_trans : a ≤ b → b ≤ c → a ≤ c
-- After apply Nat.le_trans, the infoview shows a ?m. What does it stand for, and
-- what decides its value?

example (a b c d : Nat) : a ≤ b → b ≤ c → c ≤ d → a ≤ d := by
  sorry

-- ============================================================
-- 6. revert and generalize
--    revert h             the reverse of intro: move h back into the goal
--    generalize e = x     replace the expression e in the goal with a new x
--    generalize h : e = x   the same, but remember it as h : e = x
-- ============================================================

-- Two tactics: revert, then exact with a single name.

example (hpq : p → q) (hp : p) : q := by
  sorry

-- Two tactics again. Revert only x, and see what goes with it.

example (h : ∀ y, P y → Q y) (x : α) (hx : P x) : Q x := by
  sorry

-- The details of the number don't matter here. Get rid of them.

example (S : Nat → Prop) (h : ∀ n, S n) : S (12 * 34 + 56) := by
  sorry

-- Start with generalize 3 = x and look at the goal. Why are you stuck? Then
-- start again with the form that remembers, and finish with rw.

example : 3 + 4 = 7 := by
  sorry

-- ============================================================
-- 7. Everything together
--    You have proved most of these as terms. Use whichever tactics you like,
--    but try to give exact and apply only short terms.
-- ============================================================

example : (p → q → r) ↔ (p ∧ q → r) := by
  sorry

example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) := by
  sorry

example : ¬(p ∨ q) ↔ ¬p ∧ ¬q := by
  sorry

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
