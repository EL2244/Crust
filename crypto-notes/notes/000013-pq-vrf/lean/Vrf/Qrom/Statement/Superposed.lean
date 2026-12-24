import Vrf.Qrom.Statement.Checked
/-! # Requests in superposition

The entries of the system are the inputs in B, and they never open. Values and proofs outside B are peeks, from which the attacker
computes the outputs there with one call of H′. All calls but acts may be made in superposition.

The values on B are independent draws in the ideal game. Adv_sup is the advantage on values in this game, and
the term √(W ε) is paid once. Proofs and
their term √(W/N) are in Statement/Trees.lean. In the instance H also avoids the two cipher keys of the public key,
and one ideal cipher serves the value and the public key. -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Quantum Vrf.Core Function
open Common hiding right
variable {Q J α : Type} {R : Q → Type}

/-- All calls but acts. -/
def open' {En A P : Type} : Q ⊕ Asks En A P → Bool | .inr (.act _) => false | _ => true
section Outputs
variable {S : System Q R} {Y En : Type} (cell : En → S.Entry) (name : S.Pub → En → J) (μ : PMF Y)
/-- The game with random outputs, played against the values. It asks for a value to learn whether there is one. -/
def toRandom : Layer S.Pub (Above cell name (Y := Y)) Prop S.Pub (Two R S.Reply) Prop :=
  let own (z : (J × S.Out) ⊕ En) : Prog _ (Two (Two R S.Reply) (Tables (J × S.Out) En Y)) Y := right (call z)
  ⟨S.Pub, _, Tables _ En Y, fun _ => μ, fun k => pure (k, k), fun c k => (·, k) <$> match c with
    | .inl (.inl x) => left (left (call x))
    | .inl (.inr z) => own (.inl z)
    | .inr (.output e) => do
      (← left (right (call (R := S.Reply) (.output (cell e))))).elim (pure none) fun _ => some <$> own (.inr e)
    | .inr (.act a) => left (right (call (R := S.Reply) (.act a)))
    | .inr (.peek p) => left (right (call (R := S.Reply) (.peek p))), fun a _ => pure a⟩
end Outputs
/-- **Requests in superposition.** True outputs against random ones if no entry opens, where both terms M.delta are Adv_sup with the proofs. Part (a)
holds too with outputs in superposition, and both reductions answer a query by two calls. The ideal games are pointwise, and the real ones
are if outputs and peeks are routines (Core.Laws.SystemPlayed). -/
def Superposed : Prop := ∀ (Q J Y En : Type) (R : Q → Type) (S : System Q R) (cell : En → S.Entry) (name : S.Pub → En → J)
  (μ : PMF Y) (M : S.Sim) η k (E : Env Q R) (ε : ℝ) (A : (hashed S Y cell name).Player Prop) j q d h, M.Still η k →
  (∀ c t, NoDraw (M.defined c t)) → Tabled E all → 0 ≤ ε → (∀ c, Spread (η c) ε) → (∀ i, Counted open' onHash j q d h (A i)) →
  let rest := M.delta E η ((toValues cell name μ).run A) + √(work (j * q) d h * ε) + clash name M E η
  (simulator cell name M η).delta (world E _ μ) (fun _ => μ) A ≤ rest ∧
  ((∀ l c, ¬ S.opens l c) → |(hashed S Y cell name).real (world E _ μ) A - S.real E ((toRandom cell name μ).run A)| ≤
    rest + M.delta E η ((toRandom cell name μ).run A)) ∧
  Law.Pointwise open' (Sum.elim open' fun _ => true) 2 (toValues cell name μ).host ∧
  Law.Pointwise open' (Sum.elim open' fun _ => true) 2 (toRandom cell name μ).host ∧
  ∀ m, (∀ c t, Law.Plain all (M.defined c t) m) → Law.Pointwise open' all (max k (m + 1)) (M.game η).host ∧
    Law.Pointwise open' all (max (max k 3) (m + 1)) ((simulator cell name M η).game fun _ => μ).host

/-! ## The instance -/
section Instance
variable {K X Seed In : Type} [Fintype K] [Fintype X] [AddCommGroup X] [Fintype Seed] [Nonempty K] [Nonempty Seed]
  (key : Seed → Bool → K) (b : K → X) (B : Finset In)
/-- An ideal cipher, and H on public keys and inputs. -/
abbrev Calls (K X Seed In : Type) : (K × Bool × X) ⊕ ((Seed × X × X) × In) → Type := Two (fun _ => X) fun _ => K
/-- One user with the public key E_a(k + b a) + k at two cipher keys a that a seed names, and the value E_a(k) + k for a = H(pk, x). -/
@[reducible] def cipher : System _ (Calls K X Seed In) :=
  let E (a : K) (x : X) : Prog _ (Calls K X Seed In) X := left (call (R := fun _ => X) (a, true, x))
  let val (pk : Seed × X × X) (x : In) (k : X) := do pure ((← E (← right (call (R := fun _ => K) (pk, x))) k) + k)
  { Pub := Seed × X × X, σ := X, Entry := B, Out := X, Act := Empty, Ans := Nothing, Peek := {x // x ∉ B}, Seen := fun _ => X,
    start := do
      let s ← sample (unif Seed); let k ← sample (unif X)
      pure ((s, (← E (key s false) (k + b (key s false))) + k, (← E (key s true) (k + b (key s true))) + k), k),
    output := fun pk x k => some <$> val pk x k, peek := fun pk x k => val pk x k,
    act := fun _ a => a.elim, done := fun _ _ => true, opens := fun _ _ => False }
/-- The simulator has no key. It draws H on B first, lets H avoid these values elsewhere, and keeps a value for each cipher key. -/
def keyless : (cipher key b B).Sim :=
  let V : K ⊕ In × Finset K → Type := Two (fun _ => X) fun _ => K
  let H (t : (Seed × X × X) × (B → K)) (x : In) : (cipher key b B).Reads V K := if h : x ∈ B then pure (t.2 ⟨x, h⟩) else
    left (right (right (call (R := fun _ => K) (x, Finset.univ.image t.2 ∪ {key t.1.1 false, key t.1.1 true}))))
  { τ := (Seed × X × X) × (B → K), Z := _, V := V, ν := fun | .inl _ => unif X | .inr z => given (unif K) (· ∉ z.2),
    start := (fun t => (t.1, t)) <$> sample (unif _),
    oracle := fun
      | .inl c, t => (·, t) <$> left (left (left (call (R := fun _ => X) c)))
      | .inr z, t => (·, t) <$> if z.1 = t.1 then H t z.2 else left (left (right (call (R := fun _ => K) z))),
    defined := fun _ _ => pure true, agrees := fun a => a.elim, act := fun a => a.elim, keeps := fun a => a.elim,
    peek := fun x t => do left (right (left (call (R := fun _ => X) (← H t x)))) }
end Instance
/-- **The instance:** Adv_sup ≤ √(2 W/N) + 2^-31 for keys of 256 bits, |B| ≤ 2^64 and W ≤ 2^128. All calls count. -/
def Instance : Prop := ∀ (K X Seed In : Type) [Fintype K] [Fintype X] [AddCommGroup X] [Fintype Seed] [Nonempty K] [Nonempty Seed]
  (key : Seed → Bool → K) (b : K → X) (B : Finset In) (A : (cipher key b B).Player Prop) j q d h, (∀ s, key s false ≠ key s true) →
  (∀ i, Counted all all j q d h (A i)) → let W := work (j * q) d h; let t : ℝ := B.card + 2
  let δ := (keyless key b B).delta (beside (idealCipher K X) (.random fun _ => unif K)) (fun _ => unif X) A
  δ ≤ √(2 * W / Fintype.card X) + √(W * t / Fintype.card K) + t ^ 2 / Fintype.card K ∧
  (Fintype.card K = 2 ^ 256 → B.card ≤ 2 ^ 64 → W ≤ 2 ^ 128 → δ ≤ √(2 * W / Fintype.card X) + 1 / 2 ^ 31) ∧
  (keyless key b B).Still (fun _ => unif X) 2
end Vrf.Qrom.Normal
