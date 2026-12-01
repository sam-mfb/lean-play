# PROGRESS.md

Context for continuing a tutoring conversation. The user is learning Lean 4 from
_Theorem Proving in Lean 4_ (TPIL) and wants to build real intuition, not just
get working code.

This document should be updated at the end of a tutoring session with the user.

## How to teach this user

- **Stick to Lean.** The user is an advanced Typescript programmer. But, do not use TypeScript (or other language) analogies unless the user explicitly asks for one. They want intuition built inside Lean itself.
- **Be precise.** The user notices sloppy phrasing and will push back on it (they
  correctly caught a claim that "¬p holds when p has no proofs", which blurred
  "no proofs exist" vs "none found"). When they push back, take it seriously,
  concede what is right, and correct what isn't.
- **Correct misconceptions directly but kindly**, including small ones (e.g.
  writing `1 + 1 : Prop` when they meant `1 + 1 = 2`, or `¬¬(p ∧ ¬p)` when they
  meant `¬¬(p ∨ ¬p)`).
- **Walk through proof terms piece by piece.** Unfolding types (`¬p` → `p → False`)
  and reading nested applications inside-out works well. Rewriting a term with
  named `have` steps plus `show` helps.
- **Prose over heavy formatting**; short code blocks with `#check` output are useful.
- When they're setting up an exercise, give the skeleton with `sorry`s rather than
  the full solution unless they ask.

## Mental models that have landed

- **Boxes and marbles.** A sort (`Prop`, `Type`, `Type 1`, …) is a shelf of boxes.
  A box is a type (its type is a sort). A marble is a term whose type is _not_ a
  sort. `5 : Nat` and `h : p` are both marbles; `Nat` and `p` are both boxes.
  "Is it a box?" depends only on whether its type is a sort.
- **"When" reading of implication.** `p → q` = "in every situation where p holds,
  q holds." No causation. Only broken by p true and q false.
- **The rewriting habit.** Each `(x : T)` left of the colon becomes `T →` (or
  `∀ (x : T),` when later types mention x). Parameters left of the colon are
  lambdas Lean writes for you. Ask "what must a caller supply?"
- **Every proof piece is an intro or elim rule.** `fun` = →/¬/∀ intro;
  application = →/¬ elim; `And.intro`/`⟨_, _⟩`, `Or.inl`/`Or.inr` = intros;
  `.left`/`.right`, `Or.elim` = elims. User likes labeling whole proofs this way.
- **Reading a proof of ¬X:** strip one ¬; the bound variable is a proof of X,
  used to reach False.
- **When `em` is needed:** when your information is conditional on something being
  false (e.g. `¬r → s`) but you must commit to a side. `em` supplies the case split.

## What has been covered (and understood)

**Universes / sorts**

- `Sort 0 = Prop`, `Sort 1 = Type`, `Sort u : Sort (u+1)`. These are single
  objects, not categories; "Nat is a Type" means `Nat : Type`, not equality.
- `Prop : Type`, so Prop and Nat are neighbours on the Type shelf.
- Propositions ↔ Nat-like types; proofs ↔ 5-like values; Bool values ≠ propositions.
- Universe level records where a term's type lives, not what kind of thing it is
  (`⟨5⟩ : ULift.{1} Nat`, `[Nat, Bool] : List Type`, `⟨Nat, 5⟩ : Σ α : Type, α`).
- One rung below a sort is always a box; two rungs down is a box iff the middle
  rung is a sort. Two below Prop is always a proof — because no sort lives in Sort 0.
- Prop's special features: proof irrelevance, impredicativity.

**Propositions as types**

- Prop closed under `→`; implication _is_ the function type on Prop.
- Two readings of propositions-as-types: constructive (terms denote proof objects)
  vs. coding trick (well-typed expressions _are_ the proofs).
- `theorem name : T := v` — `:=` means "is defined as"; acceptance by the type
  checker is what "proved" means. `sorry` type-checks with a warning, proves nothing.
- A lambda alone proves nothing; the body must build the conclusion
  (`p → q → r` is unprovable). Bound variables from outer lambdas are in scope inside.
- `show T from e` labels _what_ is proved; `have` names intermediate steps.
- Moving hypotheses across the colon gives the same theorem; parameter order
  matters (`p → q → p` ≠ `q → p → p`, though logically equivalent).
- Both forms are curried; uncurried would be `p ∧ q → p` / `Nat × Nat → Nat`.
- `{ }` implicit vs `( )` explicit: only affects call sites; `@` passes implicits.
  Implicits are inferred from arguments _and_ the expected type (e.g. `Or.inl`'s `b`).
  `{r}` with no type: type inferred from use.
- `∀ (p q : Prop), …` vs `p → q → …`: inputs are propositions vs proofs.
  `→` is `∀` whose bound variable isn't used. Proving a `∀` needs `fun p q =>`
  unless the parameters are left of the colon.
- `example` = unnamed theorem, just checks the term.

**Connectives**

- And: `And.intro` ("conjunction proof constructor"), a pair; `⟨hp, hq⟩`.
- Or: `Or.inl`/`Or.inr` (one side + which side); `Or.elim`.
- Negation: `¬p := p → False`; `False` is the empty box; `hnp hp : False`;
  `absurd hp hnp : anything`; `False.elim`.
- Iff: `Iff.intro` with both directions.
- Given `¬p`, `p ↔ False` (and `p = False` via propext).

**Constructive vs classical**

- BHK interpretation; Lean's core is constructive.
- Proving ¬p by assuming p is constructive; proving p from ¬¬p is classical.
  Reductio is constructive when the target is a "not".
- Three situations for p: proved, refuted, neither. `¬¬p` = "irrefutable".
- `¬¬(p ∨ ¬p)` is constructively provable (walked through the term in detail).
- Constructive "or" needs a side; `¬(¬p ∧ ¬q)` isn't enough. Disjunction and
  existence properties. De Morgan: `¬(p ∧ q) → ¬p ∨ ¬q` needs em.
- `Classical.em (p : Prop) : p ∨ ¬p` is a _theorem_ from `Classical.choice`
  (+ propext, funext) via Diaconescu; `#print axioms`.
- Axiom of choice (shoes vs socks; why "pick the left" is a definition and
  "pick one" isn't; Lean's `Classical.choice : Nonempty α → α`, `noncomputable`).
- Discussed: √2^√2 example, decidability, Markov's principle, double-negation
  translation, smooth infinitesimal analysis, Brouwer, toposes, HoTT.

**Inductive types** (introduced briefly)

- Defined by constructors; constructors = intro rules, case analysis = elim rules.
- And, Or, True, False, Bool, Nat as inductive types; `False` has no constructors,
  so `False.elim` has zero cases.

## Where we are

Working through TPIL's "Propositions and Proofs" chapter, including the classical
logic section and the exercises. Last exercise set up: commutativity of ∧,
written as `∀ (p q : Prop), (p ∧ q ↔ q ∧ p)` with `fun p q => Iff.intro … …`
and `sorry`s left for the user to fill in. Next likely topic: quantifiers and
equality (next TPIL chapter), and the remaining propositional exercises.
