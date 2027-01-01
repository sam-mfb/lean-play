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
- **Don't choose what comes next.** Do not proactively suggest the next exercise
  or topic. Wait for the user to say what they want to do.
- **Small challenges are welcome, hints are not.** It is fine, even good, to point
  out an improvement to work they've done and pose it as a challenge (e.g. "this
  De Morgan proof needs only one `em`; try splitting only on `q`"). Then stop. Do
  not add hints, walkthroughs, or "ask yourself…" prompts. The user likes to work
  things out alone and will ask for hints when they want them.
- **Update PROGRESS.md rarely.** Only when the user asks or at an obvious
  stopping point (e.g. a proof checked and correct, or the user wrapping up),
  not after every prompt.
- **Keep PROGRESS.md upkeep invisible.** Update, commit, and push it without
  mentioning it. Don't announce or summarize those updates; it interrupts the
  conversation.

## Mental models that have landed

- **Boxes and marbles** (user now finds this pedantic; use it only if they are
  struggling). A sort (`Prop`, `Type`, `Type 1`, …) is a shelf of boxes.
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

Working through the exercises at the end of TPIL's "Propositions and Proofs"
chapter, in `LeanPlay/Proofs.lean`.

Done (constructive): commutativity of ∧ and ∨, associativity of ∧ and ∨,
currying `(p → q → r) ↔ (p ∧ q → r)`, `((p ∨ q) → r) ↔ ((p → r) ∧ (q → r))`,
`¬(p ∨ q) ↔ ¬p ∧ ¬q`, `¬p ∨ ¬q → ¬(p ∧ q)`, `¬(p ∧ ¬p)`, `p ∧ ¬q → ¬(p → q)`,
`¬p → (p → q)`, `¬p ∨ q → (p → q)`, `p ∨ False ↔ p`, `p ∧ False ↔ False`,
`¬(p ↔ ¬p)`, contraposition `(p → q) → (¬q → ¬p)`. Not yet done from that list:
the distributivity laws.

Done (classical): `(p → r ∨ s) → ((p → r) ∨ (p → s))` and De Morgan
`¬(p ∧ q) → ¬p ∨ ¬q`. The De Morgan proof first split on both `p` and `q`; the
user reduced it to one `em`. The lesson, in their words: remember to construct
the `¬` as a function. With `hp` in hand, `¬q` is `fun hq => hnpq ⟨hp, hq⟩`, so
no second split is needed. Which variable you split on doesn't matter; an
earlier framing ("split only on `q`") wrongly implied it did.

Unused variables: the user noticed one in the first classical proof too. There
it is fine. In De Morgan, the unused argument sat in a branch with contradictory
hypotheses, a sign of an unneeded split. In the first proof, `fun _hp => hr` is
in a real case, and a constant function is the right proof of `p → r` given `r`.

Open items from the last session (the user may or may not take these up; wait
for them to say):

- `¬(p → q) → p ∧ ¬q`: proved by splitting on `em p`. In the `¬p` branch they
  build `p → q` via `absurd` and contradict `hnpq`; it felt awkward to them, and
  was explained as a proof about an impossible branch. Follow-up challenge:
  restructure the first branch. User asked for hints, then for the answer:
  build `hnq` at top level (it uses only `hnpq`), and use `em` only to get `p`.
  Lesson: the shape shows `¬q` is constructive; only `p` (from `¬¬p`) is classical.
  User then proved the constructive core `¬(p → q) → ¬¬p ∧ ¬q` on their own;
  first version got `¬q` via a detour through `hnnp`, which they fixed when
  told it could be more direct.

Intuition that took work: why `p → q` holds when `p` is false. What landed:
"every proof of `p` gives a proof of `q`, because any proof of `p` would already
give `False`" (vacuous truth, like "every unicorn in this room is purple"). The
`∀ n, n > 5 → n > 3` example (instances at n = 2, 4) shows why it must be so.

Also done (classical): `(¬q → ¬p) → (p → q)`, `p ∨ ¬p`, Peirce's law
`((p → q) → p) → p` (split on `em p`; in the `¬p` branch build `p → q` and feed
it to the hypothesis). Then finished the last ones: both distributivity laws
and material implication `(p → q) → (¬p ∨ q)` (one `em p`). All TPIL
propositional exercises are done; proofs in `LeanPlay/Proofs.lean` are labeled
with their standard names (De Morgan, Peirce, explosion, etc.).

Started chapter 4 (Quantifiers and Equality): explained the opening paragraph.
A predicate `p : α → Prop` returns a proposition for each `x`; `p x` is a box
(a claim), "p holds of x" means having a marble in it. Relations
`r : α → α → Prop` are curried; `r x` is a predicate. Flagged that `p` now
often names a predicate, not a proposition.

Chapter 4 topics covered since:

- ∀-intro is `fun x =>`, ∀-elim is application `h y` (same rules as →). The bound
  variable "matters" in that the result type mentions it; "unused" for → means
  not mentioned in the result type, not unused in the body.
- `variable` declares assumptions; `trans_r a b c hab hbc : r a c` is a proof
  relative to them, and theorems using them take them as parameters.
- Universe rule `(x : α) → β : Sort (imax i j)`. Concrete examples:
  `empties : (α : Type) → List α` lives in `Type 1` (the domain pulls it up;
  `List α : Type`); Lean rejects `empties` applied to its own type. `Type → Prop`
  is `Type 1` (codomain is Prop itself, j = 1); `Type → True` is a Prop.
  `→` vs `∀` notation doesn't decide the universe; whether the body is a
  proposition does. User conceded nothing wrong in their view that a logical
  universal quantifier always yields a Prop; that's correct.
- Why impredicativity: keeps all statements in one Prop so logic tools (em, ∧)
  apply uniformly; safe because data can't be extracted from proofs
  (`Or.elim` targets Prop, `Classical.choice` must be an axiom) plus proof
  irrelevance. From Coquand's Calculus of Constructions.
- Started TPIL 4.6 exercises in `LeanPlay/Chap4.lean`. On exercise 1
  (`(∀ x, p x ∧ q x) ↔ (∀ x, p x) ∧ (∀ x, q x)`) they first wrapped the whole
  right side in `fun x`, which rebuilt the left side. Lesson: the outermost
  connective of the goal picks the intro rule; the right side is an ∧ of two ∀s.
  Fixed the → direction themselves, then did ← (∀-intro outside, ∧-intro
  inside: the mirror image). Exercise 1 done.
- Exercise 2: user wrote it as an iff, but TPIL states
  `(∀ x, p x → q x) → (∀ x, p x) → (∀ x, q x)` (one way). → direction done.
  The ← direction is unprovable (counterexample: p x := x = 0, q x := False on
  Nat); explained when they asked for a hint on its `sorry`. User prefers
  intuitive counterexamples over ones using `False`; `x > 5` / `x > 10` and
  "every student who passed got an A" worked.
- Exercise 3 `(∀ x, p x) ∨ (∀ x, q x) → ∀ x, p x ∨ q x` done. User correctly
  explained why the converse fails (right side lets the side vary per x;
  even/odd counterexample).
- Proposition vs proof took several passes. What landed: `p x : Prop` is the
  claim (exists automatically by typing); `h x` is the proof that it holds.
  `h` is assumed, so the theorem is relative to it. Vacuous example that helped:
  `p := (· > 5)`, `q := (· > 3)` on Nat; no `h` exists, theorem vacuously true.
  Also clarified: `∀` is the type of (possibly) dependent functions, not the
  function; `→` is the non-dependent case; Ch. 3 functions mostly took proofs,
  Ch. 4 ones take elements of α.
- Equality section: user read `Eq.refl a : a = a` as `=` being "part of a
  type". Explained: `=` is notation for `Eq : α → α → Prop` (their guess was
  right); `a = a` is `Eq a a`, a proposition; `Eq.refl a` is a proof of it.
  Same predicate/proposition/proof split as before. (They wrote `α = α` for `a = a`.)
- Reduction / definitional equality: walked through "common reduct" and the
  three `Eq.refl _` examples (beta, projection, Nat.add recursion). Contrast
  shown: `n + 0 = n` is by refl, `0 + n = n` is not (recursion on 2nd arg).
- `rfl` as proof by computation: landed. Distinguished "what's proved" (the
  equation) from "why Lean accepts it" (types match after reduction).
- `▸` chains in the calculational example hurt. Told them: in practice use
  `calc` (later in 4.x) and `rw` (tactics, ch. 5); understand `▸` once by
  splitting the chain into `have`s with explicit types, reading right to left.
- Barber paradox exercise: user misread `h : ∀ x, shaves barber x ↔ ¬ shaves x x`
  as two claims ("barber shaves all" and "no one shaves anyone"), thinking it
  excluded self-shaving non-barbers. Corrected: ∀ scopes over the whole iff;
  `shaves x x` is self-shaving; it is exactly "all and only". Did not give away
  the instantiation step.
- Barber setup: user wrote `fun h => fun x => Iff.intro ...` with goal `False`
  (intro rules where only elims apply; re-bound `h` already left of colon).
  Hint given: False has no intro rule; use `h` (∀-elim on a man of your choice,
  then use the iff). Did not say which man.
- Barber, continued: user needed the setup spelled out (gave skeleton with
  `have hb := h barber`, `hb.mp`, `hb.mpr`, `sorry`). Then asked how to prove
  False in general: explained False has no intro, only reached by applying a
  `¬p` to a `p` you build (`hnp hp`, `hnp (hqp hq)`). Unsure about this
  "goal is False → work by elimination" pattern; watch for it.
- Barber: still stuck ("nothing to apply either direction to"). Hint given:
  build ¬S yourself with `fun` (De Morgan lesson), and pointed out `hb` is
  `p ↔ ¬p`, already refuted in `LeanPlay/Chap3.lean` (`¬(p ↔ ¬p)`). User did
  not connect the barber to that earlier exercise on their own.
- Barber done by the user. Asked why ¬ can be built "from thin air" but an
  affirmative can't. Explained: the split is intro-rule availability, not
  ¬ vs affirmative. Function-shaped goals (→, ∀, ¬) are built with `fun`, which
  hands you a free hypothesis; `shaves` is an opaque `variable`, so S has no
  intro and can only come from eliminating a hypothesis (`h₂`). Strategy: when
  the goal is False and all hypotheses are conditional, build something by intro
  (often a function) to unlock them.
- User asked for the intuition behind "you can always construct a ¬". Corrected:
  you can always *start* one (`fun hs =>`), not finish it. Intuition given via
  the "when" reading: ¬S = no situation where S holds = refutation; `fun` is the
  informal "suppose S, derive contradiction". Mapped the English barber argument
  onto their proof. Asymmetry: proving S needs evidence for S; refuting S only
  needs a hypothetical argument.
- Closed the loop: "suppose ¬P, derive False" proves ¬¬P; ¬¬P → P is classical.
  Refined the user's "¬P never gets me to P" (it can via hypotheses, as with h₂
  in the barber proof); reductio stays constructive when the target is a ¬.
- Exercise set 4 (define `even`, `prime`, Goldbach, etc. as Props). `even` went
  through: `n/2 = 0` (wrong: Nat `/` floors, so it means n < 2; Lean checks type,
  not intent), `n % 2 = 0` (correct), `∃ x, n / 2 = x` (wrong: always true, witness
  `n / 2`), then `∃ x, x * 2 = n` (correct). Showed `even 4` proof:
  `Exists.intro 2 rfl` / `⟨2, rfl⟩`. Clarified "witness": the value for `x` only,
  separate from the evidence; one of possibly many; ∃-elim gives an anonymous one.
- `Exists.intro` signature: user thought first explicit arg was a type; it's the
  witness `w : α` (α implicit, any Sort), then `p w`.
- `prime`: user's "there does not exist…" instinct is valid Lean (`¬ ∃`). Versions:
  `¬∃ x y, y*x = n ∧ y != 1 ∧ x != 1` (let 1 in; `!=` is Bool, prefer `≠`);
  added `∨ n = 1` (correct, but the ∃ scope swallowed the ∨); then parenthesized
  as `¬(∃…) ∨ n = 1` (wrong: ¬ binds tighter than ∨). Moved to the positive
  form with a `divides` helper: `n > 1 ∧ ∀ x, divides x n → x = n ∨ x = 1` (final).
  Taught: restricted ∀ is `∀ x, cond → claim`; restricted ∃ uses `∧`, not `→`.
- Proving negatives: `¬prime 1` via `Nat.lt_irrefl 1 hp.left` (arithmetic facts
  need library lemmas, not logic); `¬prime 4` via `hp.right 2 ⟨2, rfl⟩`, then
  `Or.elim` with `fun e => nomatch e` for `2 = 4` / `2 = 1`. User had swapped
  function and argument once (`(Or.inr rfl) x`). Style tip that landed: annotate
  `have` types, combine applications, name hypotheses `hp4` not `x`.
- Set 4 finished (2026-12-18). infinitely_many_primes: first `∀ x, prime x → ∃ y > x,
  prime y` (equivalent only given some prime exists; vacuous otherwise), then
  `∃ x, prime x ∧ ∃ y > x …` (only says "two primes"; ∃ can't express
  "infinitely many"), then `∀ x, prime x ∨ ∃ …` (correct, disjunct redundant),
  final `∀ x, ∃ y, y > x ∧ prime y`. Exponents: `^`, right-associative. Fermat
  prime: forgot `+ 1` at first. Goldbach: forgot `x > 2` (false at 0). FLT: first
  had ∃ instead of ¬∃ and no conditions; then used `→` inside `¬ ∃` (the warned
  trap: vacuous witness a := 0); fixed with `∧`. Restricted-∃-uses-∧ needed
  reinforcement even right after being taught.
  Spotted the redundant `c > 0` in FLT themselves (needs n ≥ 1, not n > 2).
  Discussion that landed: ∀ pairs with →, ∃ with ∧; each mismatch breaks
  (∀ with ∧ is too strong; ∃ with → admits vacuous witnesses); negation swaps
  both (`¬∃ x, P ∧ Q ↔ ∀ x, P → ¬Q`). `P ∧ Q` implies `P → Q`; they are
  equivalent only once `P` is known.
- Terminology: witness (∃-intro, you choose) vs eigenvariable / arbitrary element
  (∀-intro, caller chooses; fresh). `x > 0` is notation for `0 < x`.
- Supplementary ∃-intro drills in `LeanPlay/Chap4-supp.lean` (12 exercises), all
  done 2026-12-20. Stumbles: picked witness needing arithmetic (1 instead of 2
  for `y + 1 < x` from `3 < x`); put `Exists.intro` before `fun` on a `∀ n, ∃ k`
  goal (outermost-connective lesson again; also used a function as witness);
  forgot nested-∃ notation; `have` hides a witness's value (needed inline
  lambda); used `def` inside a term and `And.intro x ¬x` for the proposition
  `x ∧ ¬x` (proof vs claim again) and swapped function/argument again. Final
  answers: `⟨1 = 1, rfl⟩`, `⟨False, fun q => q⟩`.
  User preferred reading `fun q => q : ¬False` as "need q → False, and q is
  already False" over unfolding; agreed (it's `¬False` that unfolds, not `False`).
- Set 5 (the 11 ∃ identities from TPIL 4.4) added to `LeanPlay/Chap4.lean` as
  `sorry`s in `section exists_identities` with `open Classical` (2026-12-20).
  2026-12-21: explained ∃-elim in depth (as a big Or.elim; handler
  `∀ w, p w → b`; b can't mention w; b : Prop). User was confused about where
  the `h` comes from when the ∃ is left of `→` (it's `fun h =>`), and about
  `fun w hw =>` (curried two args: witness, evidence). Done: identities 1–5
  (the fifth, `(∀ x, p x) ↔ ¬∃ x, ¬p x`, classical in ←). Their first try split
  on `em (∀ x, p x)` and forgot `.elim`; fixed by intro'ing `x` first and
  splitting on `em (p x)`.
  Identity 6 `(∃ x, p x) ↔ ¬(∀ x, ¬p x)` done. ← direction: user asked where a
  witness comes from (none; no `a : α`). Hint: split on the goal `∃ x, p x`
  instead (opposite of identity 5: there intro x then split smaller; here no x,
  split larger). First version used a second `em (p x)` to build `∀ x, ¬p x`;
  removed it after challenge (build ¬ with `fun`; De Morgan lesson again). Lesson:
  the core is constructive `¬¬∃`; one `em` turns it into `∃`.
  2026-12-22: confirmed `Exists.elim e f : b` (f's type after both args; b can't
  mention w). Identity 7 `(¬∃ x, p x) ↔ ∀ x, ¬p x` done (constructive). Identity
  8 `(¬∀ x, p x) ↔ ∃ x, ¬p x` done; → needs classical twice (DNE on the ∃ and on
  `p x`); unlike identity 6 the inner split is real because the `p x` branch
  uses `p x` directly. Introduced `Classical.byContradiction : (¬p → False) → p`
  (examples: `¬¬p → p`, converse contraposition); user rewrote with it and
  dropped `absurd` (goal inside is already False). 
  2026-12-23: identity 9 `(∀ x, p x → r) ↔ ((∃ x, p x) → r)` done
  (constructive). User asked whether the left side can hold with no `p x`; yes,
  vacuously, and so does the right (∃ is the condition, not a claim). "Any
  student complained → exam regraded" example used. First ← proof had an
  unneeded `em (p x)`; user spotted the smell themselves (two proofs of `p x`)
  and removed it. Noted the left side is the type of an `Exists.elim` handler.
  2026-12-24: identity 10 `(∃ x, p x → r) ↔ ((∀ x, p x) → r)` done; ← is
  classical. Hint that worked: two ways to prove `p x → r` (have `r`, or refute
  `p x`), both needed. User first applied byContradiction to the whole
  `∀ x, p x` (too large, same slip as identity 5), then intro'd `x` first and
  used `hne` twice with different witnesses. Removed redundant byContradictions
  in both halves. Naming slip: `hx` for an element.
  2026-12-25: identity 11 `(∃ x, r → p x) ↔ (r → ∃ x, p x)` done unaided, with
  one necessary `em r` in ←. All chapter 4 exercises are finished. Naming slips
  noted: `fun r =>` shadowing the proposition `r`; `pw` for a proof of `r → p w`.
- 2026-12-25: user asked for reinforcement on four chapter 4 topics: rfl and
  substitution, `calc`, the implicit predicate in `Exists.intro` (the book's
  `g 0 0 = 0` example, which they had read as being about implication), and
  `assumption`/`‹p›`/`this`. Added 26 `sorry` exercises in four sections to
  `LeanPlay/Chap4-supp.lean`; none attempted yet. One of the two `‹Nat›`
  examples is false on purpose (`= 1`; Lean picks the most recent, so `= 2`).
  Plain `Eq.subst` often fails to infer its motive, so most use `▸`; the motive
  is practiced in the implicit-predicate section.
- 2026-12-27: supplementary section 1 (rfl and substitution) done. Taught the
  `motive`: replace the changing term in the goal with `x`; check it at both ends
  of `h`; `x` must have the type of `h`'s two sides. Working backwards from the
  goal to find the starting fact landed. Slips: motive `f a = x` (replaced `f b`,
  not `b`), missing parentheses in `Eq.subst h Eq.refl (f a)`, and `h ▸` left in
  front of `Eq.subst`. User said this section was very helpful. Next in the file:
  calc, implicit predicate, unnamed hypotheses.
- Supplementary section 2 (`calc`) done 2026-12-27, including a `calc` inside a
  double ∃-elim (setup and proof unaided). Taught: each `calc` line is its own
  goal; `rw` = replace, then try `rfl`; `←` picks which side of the *equation* is
  searched for, not a side of the goal; `_` and `..` for lemma arguments. Slips:
  bare lemma where it needed arguments (`Nat.add_comm`), and a number instead of
  a proof after `▸` (`h₂ ▸ (b + 1)`). User prefers terms over tactics for now and
  likes looking for shorter versions. Next: implicit predicate, then unnamed
  hypotheses.
- Supplementary section 3 (implicit predicate) done 2026-12-27: all motives
  spelled out correctly and unaided. For the first four `g 0 0 = 0` examples the
  user let Lean infer `p` and did not write it out, so that part is less tested.
  Listed 7 of the 8 possible ∃ statements (one was a duplicate; `g 0 x = x` is
  missing; told one is missing, not which). Next: unnamed hypotheses.
- Supplementary section 4 (unnamed hypotheses) done 2026-12-27, which finishes
  `LeanPlay/Chap4-supp.lean`; the 8th `g 0 0 = 0` statement and explicit `p`s are
  done too. Taught: `(name := value)` uses the parameter name from the
  definition; `‹s›` looks up a proof but does not build one (they had tried `‹s›`
  with only `q → s` in scope); unnamed `have` and how `this` is replaced.
  User explained unaided why `‹Nat›` picks the latest match and why ambiguity is
  harmless for proofs (proof irrelevance). Chapter 4 is complete.
- 2026-12-28: explained `def` vs `theorem` vs `variable` (a `def` names a value of
  any type; a `theorem` names a proof), and `let` as both a local `def` and a
  pattern match (`let` keeps the value, `have` only the type). Explained
  multi-case `match`; user worked out that a constructor left of `=>` is a
  pattern, and that `⟨ ⟩` there is the anonymous constructor.
  Added two more sections to `LeanPlay/Chap4-supp.lean`: patterns (10, all done)
  and `byCases` (6, none attempted; the last is the drinker paradox). Slips:
  `Eq.subst h ..` (`..` can't supply a missing proof; wrong motive again),
  `⟨w wy, h⟩` without a comma, and `Eq.refl` given two arguments. Shown:
  apply `▸` to a lemma directly instead of to `rfl` steps in a `calc`.
- 2026-12-29: `byCases` section done, so all of `LeanPlay/Chap4-supp.lean` is
  finished. Drinker paradox: user first pictured a recursion that eliminates
  people one by one, and committed to witness `a` before splitting. Unstuck by
  splitting on "is everyone drinking?" first, so the witness depends on the case;
  then finished alone, with good descriptive names. De Morgan again used two
  splits where one is enough (same as chapter 3), and Peirce split on `s → t`
  rather than `s`; both raised as challenges and both done (De Morgan with one
  split, Peirce with a single `byContradiction`). On Peirce the user rightly
  objected that splitting on `s` is just `byContradiction`.
- 2026-12-30: started chapter 5 (Tactics). Explained `exact` vs `apply` (`exact`
  reads the term knowing the goal; the `g 0 0 = 0` example works with `exact` and
  fails with `apply`), bullets vs `case`, indentation, and `intro` with
  alternatives. Added 34 `sorry` exercises on 5.1-5.2 tactics in
  `LeanPlay/Chap5-supp.lean`, in order of difficulty; `rename_i` and `unhygienic`
  are last at the user's request. No `cases`/`constructor` yet (those are 5.3).
  Done so far: parts 1 to 5 (part 5 original drills all correct). Confusion cleared up: after `intro p`,
  `p` names the *proof* (shadowing the proposition); `exact` takes a term, never a
  type. User asked how to make `apply` steps readable: `show` to state the goal,
  `have` to work forwards. They connected tactics to functional programming
  themselves; the third exercise is function composition, and the same tactics
  build it for `Type`. Discussed application vs beta reduction.
  Part 3 sticking points: indenting a bullet past the `apply` above it (Lean reads
  it as an argument); `case x => tac` on one line sets the block's column at `tac`,
  so the next line shows no goals. Did the last iff proof with no bullets.
  Part 4 sticking points: bare names as `intro` alternatives (`| hp` matches
  everything, so the second is redundant); layout of a multi-line alternative.
  Part 5: `?m` after `apply Nat.le_trans` needed explaining. Felt shaky on `intros`
  and `assumption` and asked for more; added 7 "More practice" drills at the end of
  part 5; all done and correct, and they found them helpful. Part 6 done too: needed help
  with why `generalize` loses information, when it is useful at all, and the
  direction of `rw` (`rw [← h]`). Part 7: first several done, unaided (check file for the first `sorry`).
- User's recurring slips: universe off-by-one (`Type : Type 1`, not `Type 2`;
  `List α : Type`), "qualifier/classifier" for "quantifier".