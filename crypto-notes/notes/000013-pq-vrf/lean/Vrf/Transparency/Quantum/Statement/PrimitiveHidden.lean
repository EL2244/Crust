import Vrf.Transparency.Quantum.Statement.Primitive
import Vrf.Transparency.Quantum.Statement.HiddenLifts
import Vrf.Transparency.Quantum.Statement.Histories
/-! # Theorems 3 and 4 where the attacker calls an ideal permutation

One permutation serves the generations' keys, the entries' keys and the function `G` of the carry check. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Fintype Alternating Anchored
variable {X K S F Sh C Sd Z P α : Type} [Field F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}

/-- Calls to the permutation are answered from the table `g`. -/
def fixHidden (g : Bool × F → F) (A : Anchored.Attacker X K S F Sh C P Sd (Two (fun _ : Bool × F => F) V) N) :
    Anchored.Attacker X K S F Sh C P Sd V N := A.via fun
  | .pass (.inr (.inl c)) => pure (g c) | .pass (.inr (.inr z)) => call (Anchored.Call.pass (Sum.inr z))
  | .pass (.inl x) => call (Anchored.Call.pass (Sum.inl x)) | .put n x y c e => call (Anchored.Call.put n x y c e)
  | .audit l => call (Anchored.Call.audit l) | .lookup x => call (Anchored.Call.lookup x) | .rotate e => call (Anchored.Call.rotate e)
  | .steal j => call (Anchored.Call.steal j)
/-- **Theorem 4 for an ideal permutation,** with `a` registrations and updates, `u` audits, `l` lookups and `s` shards to a list. The
counts are for all oracles and the permutation together, and each of the `m` labels counts as a round. -/
def IdealHidden : Prop := ∀ (X K S F Sh C Sd Z Pf K' : Type) (V : Z → Type) [Field F] [AddCommGroup K] [AddCommGroup Sh] [Fintype F]
    [Fintype K] [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] (inn out : K →+ F) (key : F → K) (short : F →+ Sh)
    (κ N : ℕ) [NeZero N] (Γ : (π : Equiv.Perm F) → System ((Ideal.cipher inn out key short π).rel (S := S)) V Pf K') T keep dig le cutA cut
    first hidden (E₀ : Env Z V) ε (A : Anchored.Attacker X K S F Sh C Pf Sd (Two (fun _ : Bool × F => F) V) N) (a u l s q d h : ℕ),
  let c := Ideal.cipher inn out key short
  let real π b := (anchoredWorld E₀).Pr ((Anchored.labelling (c π).E).real (Γ π)
    (stored keep (sealed (c π) (Anchored.run (c π) dig le cutA cut first hidden b (fixHidden (both π) A)))))
  let m := l + 4 * a * N
  let W := work q (max d (m + 1 : ℕ)) (h + N + 2 * m + 7 * a * N + 1 : ℕ)
  κ = 128 ∨ κ = 136 → Ideal.Sized κ inn out → Setting F Sh → (unif F).map key = unif K → Whole E₀ → (∀ π, Hides (Γ π) T E₀ keep ε) →
  (∀ l, ∀ s ∈ cutA l, s ⊆ l) → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ r, r.length ≤ a → (cutA r).length ≤ s) →
  (∀ r, r.length ≤ a → (cut r).length ≤ s) → Orders A a u l → Asks all q d h A → m ≤ 2 ^ 56 →
  |Ideal.ideally fun π => real π false - real π true| ≤ 2 * ε q d h (u + l + (N - 1) * (3 * s + 2)) + 2 * N * (4 / 2 ^ (320 - κ)) +
    2 * N * modeFigure 1 W + 2 * modeFigure 4 W + 2 * (a * N) ^ 2 / 2 ^ 320

/-- **Theorem 3 for an ideal permutation,** for clients that see roots and paths and open at most `m` entries. The assumption on
sums fails for a share `2^-(2^40)` of the permutations at most. Collisions of the digest and of the tree's hash stay as a term. -/
def IdealHistories : Prop := ∀ (X K S F Sh C Sd A Pf K' Z G N : Type) (V : Z → Type) (R : G → Type) [Field F] [AddCommGroup K]
    [AddCommGroup Sh] [Fintype F] [Fintype K] [Fintype Sd] [Nonempty Sd] (inn out : K →+ F) (key : F → K) (short : F →+ Sh) (κ : ℕ)
    (H : Anchored.Hash X S F C Sd) (T : Merkle.Tree (Pk S F) F F N)
    (Γ : (π : Equiv.Perm F) → System ((Ideal.cipher inn out key short π).rel (S := S)) V Pf K') (E : Env G R) (E₀ : Env Z V) ε
    (n m q d h : ℕ) (B : Prog _ (Two (fun _ : Bool × F => F) (Two (Others R S F C A Sd) V)) (Rooted X K S F Sh C A Pf N n)),
  let c := Ideal.cipher inn out key short
  let W := beside (beside E (.random fun _ : Closing S F C A => unif ((Fin 4 → F) × Sd))) E₀
  let opened : Answer K S F C → ℕ | .absent _ => 0 | .present _ _ chain past => chain.length + past.length
  Ideal.Sized κ inn out → κ ≤ 136 → Nat.card short.ker = 2 ^ 160 → Setting F Sh → T.Apart → Nonempty (S × Pf) → Whole E → Whole E₀ →
  (∀ π, Sound (Γ π) E₀ ε ∧ ∀ s p, NoDraw ((Γ π).verify s p)) → Counted all all 1 q d h B → Leaves (fun o => opened o.a + opened o.a' ≤ m) B →
  (Ideal.ideally fun π => Rooted.forks (c π) H T (Γ π) W (Ideal.fixing π B) (2 ^ 40)) ≤
    ε q d h + work q d (h + 2 * m + 3 * (n + 1 + m) : ℕ) / 2 ^ (320 - κ) + work q d (h + n + 1) / 2 ^ 159 + 1 / 2 ^ 2 ^ 40 +
    Ideal.ideally fun π => W.Pr ((·.isSome) <$> collider (rootedClashes (c π) H T) (Sum.elim (Clash H) T.Holds) (Ideal.fixing π B))
end Vrf.Transparency.Post
