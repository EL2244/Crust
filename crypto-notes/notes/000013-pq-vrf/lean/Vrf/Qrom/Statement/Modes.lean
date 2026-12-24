import Vrf.Qrom.Statement.Keyed
import Vrf.Qrom.Statement.Counted
/-! # Keyed modes on hashed inputs (designs/d-symmetric/proofs.md, section 3)

Users hold independent uniform keys. A request names a user and a point of the random oracle `H`. A public key counts as a request,
at the user's home point, which a public random seed names, so two users may share it. The value `v` of `H` gives a cipher key and
two one-to-one functions of the user's key `k`, and the answer is `P(z v k) + lam v k`. Further random oracles of any law, fixed
functions among them, stand beside `H`. -/
noncomputable section
namespace Vrf.Qrom.Modes
open Classical Common Quantum Vrf.Core Function
variable {K Ky Hv Us T Z G α : Type} {M : K → Type} {U : T → Type} {RG : G → Type}

/-! ## Selection -/
/-- The answers of `H`, on the points `Z`, and of the further oracles. -/
abbrev Side (Z Hv : Type) (RG : G → Type) := Two (fun _ : Z => Hv) RG
/-- `H` is uniform on `Hv`, and the further oracles have the laws `ρ`. -/
def world (Z Hv : Type) [Fintype Hv] [Nonempty Hv] (ρ : (x : G) → PMF (RG x)) : Env (Z ⊕ G) (Side Z Hv RG) :=
  Env.random fun | .inl _ => unif Hv | .inr x => ρ x
/-- The values of `H` at `n` points. -/
def hashes {n : ℕ} (x : Fin n → Z) : Prog (Z ⊕ G) (Side Z Hv RG) (Fin n → Hv) :=
  each n fun i => call (R := Side Z Hv RG) (.inl (x i))
/-- The chance that `p` gives `t` points that meet `ok` and whose values lie in the set `X` of tuples. -/
def found [Fintype Hv] [Nonempty Hv] (ρ : (x : G) → PMF (RG x)) {t : ℕ} (ok : (Fin t → Z) → Prop)
    (X : Set (Fin t → Hv)) (p : Prog (Z ⊕ G) (Side Z Hv RG) (Fin t → Z)) : ℝ :=
  (world Z Hv ρ).Pr do let x ← p; let v ← hashes x; pure (ok x ∧ v ∈ X)
/-- The selection lemma in the form used here: for distinct points the chance is at most `W^t` times the density, where `W`
counts the `t` last calls. -/
def Select : Prop := ∀ (Z G Hv : Type) (RG : G → Type) [Fintype Hv] [Nonempty Hv] (ρ : (x : G) → PMF (RG x)) (t : ℕ)
  (X : Set (Fin t → Hv)) (B : Attacker Unit (Z ⊕ G) (Side Z Hv RG) (Fin t → Z)) (q d h : ℕ), B.Caps (fun _ => true) 1 q d h →
  found ρ Injective X (B.shadow ()) ≤ work q d (h + t) ^ t * Core.mass (unif _) X

/-! ## Modes and their game -/
structure Mode (M : K → Type) (Ky Hv : Type) where
  (key : Hv → K) (z lam : (v : Hv) → Ky → M (key v)) (z_inj : ∀ v, Injective (z v)) (lam_inj : ∀ v, Injective (lam v))
variable (F : Mode M Ky Hv)
def Mode.input (v : Hv) (k : Ky) : Sigma M := ⟨F.key v, F.z v k⟩
/-- `t` values of `H` that some keys send to one input. -/
def Mode.Crowd (t : ℕ) : Set (Fin t → Hv) := {v | ∃ a, ∀ i, ∃ k, F.input (v i) k = a}
/-- Two values that one key sends to one input. -/
def Mode.Twin : Set (Fin 2 → Hv) := {v | ∃ k, F.input (v 0) k = F.input (v 1) k}
/-- The keyed call of user `u` at the value `v`. -/
def Mode.req (u : Us) (v : Hv) : Keyed.Req M (Us → Ky) :=
  { key := F.key v, z s := F.z v (s u), lam s := F.lam v (s u) }
/-- The family forwards and backwards, a test, a batch of requests, and a random oracle. -/
inductive Ask (M : K → Type) (Us T Z G : Type)
  | fwd (k : K) (a : M k) | inv (k : K) (b : M k) | test (x : T) | eval (n : ℕ) (c : Fin n → Us × Z) | side (x : Z ⊕ G)
abbrev Ask.Reply (Hv : Type) (U : T → Type) (RG : G → Type) : Ask M Us T Z G → Type
  | .fwd k _ | .inv k _ => M k | .test x => U x | .eval n _ => Option (Fin n → Sigma M) | .side x => Side Z Hv RG x
/-- All calls but requests are oracle calls. -/
def Ask.oracle : Ask M Us T Z G → Bool | .eval .. => false | _ => true
/-- Two requests have distinct points, or are the public keys of two users. -/
def Allowed (home : Us → Z) (a b : Us × Z) : Prop := a.2 ≠ b.2 ∨ a.1 ≠ b.1 ∧ a.2 = home a.1 ∧ b.2 = home b.1
/-- Three users share a home. -/
def Triple (home : Us → Z) : Prop := ∃ u : Fin 3 → Us, Injective u ∧ ∀ i, home (u i) = home (u 0)
/-- The ordered pairs of users that share a home. -/
def pairs [Fintype Us] (home : Us → Z) : Finset (Us × Us) := {p | p.1 ≠ p.2 ∧ home p.1 = home p.2}
/-- A home that two users share, and another point. -/
def Beside [Fintype Us] (home : Us → Z) (x : Fin 2 → Z) : Prop := x 0 ≠ x 1 ∧ ∃ p ∈ pairs home, home p.1 = x 0
/-- The honest users, as a relay to the game of keyed calls. A batch that would pass `Q` requests in all, or repeat a point of `H` other
than the home of two users, once each, is refused. Each other request costs one call of `H`. The state lists users, points and values. -/
def front (Q : ℕ) (home : Us → Z) : (x : Ask M Us T Z G) → List (Us × Z × Hv) →
    Prog (Keyed.Call M (Us → Ky) T (Z ⊕ G)) (Keyed.Call.Reply U (Side Z Hv RG)) (x.Reply Hv U RG × List (Us × Z × Hv))
  | .fwd k a, l => .ask (.fwd k a) fun r => .ret (r, l)
  | .inv k b, l => .ask (.inv k b) fun r => .ret (r, l)
  | .test x, l => .ask (.test x) fun r => .ret (r, l)
  | .side x, l => .ask (.side x) fun r => .ret (r, l)
  | .eval n c, l => if Q < l.length + n ∨ ¬ (l.map (fun e => (e.1, e.2.1)) ++ List.ofFn c).Pairwise (Allowed home)
      then .ret (none, l) else
      (hashes fun i => (c i).2).via (fun x => .ask (.side x) .ret) >>= fun v =>
      .ask (.keyed n fun i => F.req (c i).1 (v i)) fun y =>
      .ret (some fun i => ⟨_, y i⟩, l ++ List.ofFn fun i => ((c i).1, (c i).2, v i))

variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] [Fintype Ky] [Nonempty Ky] [Fintype Hv] [Nonempty Hv]
/-- The key is as long as the block, or a uniform answer can have the same output of the cipher as another answer with
chance at most `γ`. -/
def Mode.Apart (γ : ℝ) : Prop := (∀ v, Surjective (F.z v)) ∨ ∀ v v' y', Core.mass (unif (M (F.key v)))
  {y | ∃ k k', (⟨F.key v, y - F.lam v k⟩ : Sigma M) = ⟨F.key v', y' - F.lam v' k'⟩} ≤ γ
/-- A uniform value of `H` can have the same input as a given one with chance at most `δ`. -/
def Mode.Close (δ : ℝ) : Prop := ∀ v, Core.mass (unif Hv) {v' | ![v, v'] ∈ F.Crowd 2} ≤ δ
variable (test : Option (Us → Ky) → (x : T) → U x) (ρ : (x : G) → PMF (RG x)) (Q : ℕ) (home : Us → Z)
/-- The chance of `V` with true answers, or with uniform ones. -/
def chance [Fintype Us] (real : Bool) (p : Prog (Ask M Us T Z G) (Ask.Reply Hv U RG) α)
    (V : α × (Us → Ky) × Keyed.Log M (Us → Ky) → Prop) : ℝ :=
  Keyed.chance (unif _) test (world Z Hv ρ) real (Prod.fst <$> p.serve (front F Q home) []) V
/-- The ideal answers, from a family that the finder holds. -/
def idle (P : ∀ k, Equiv.Perm (M k)) : (x : Keyed.Call M (Us → Ky) T (Z ⊕ G)) →
    Prog (Z ⊕ G) (Side Z Hv RG) (x.Reply U (Side Z Hv RG))
  | .fwd k a => .ret (P k a) | .inv k b => .ret ((P k).symm b) | .test x => .ret (test none x)
  | .keyed .. => sample (unif _) | .side x => call x
/-- The finder draws the family, plays the ideal game, and gives `t` requested points that meet `ok`, with values in `X`. -/
def finder [Inhabited Z] {t : ℕ} (ok : (Fin t → Z) → Prop) (X : Set (Fin t → Hv))
    (A : Attacker Unit (Ask M Us T Z G) (Ask.Reply Hv U RG) α) : Attacker Unit (Z ⊕ G) (Side Z Hv RG) (Fin t → Z) := A.inside
  { σ := (∀ k, Equiv.Perm (M k)) × List (Us × Z × Hv)
    first := fun _ => .draw (unif _) fun P => .ret ((), P, [])
    host := fun x s => (fun r => (r.1, s.1, r.2)) <$> (front F Q home x s.2).via (idle test s.1)
    last := fun _ s => .ret <| if h : ∃ r : Fin t → Us × Z × Hv, (∀ i, r i ∈ s.2) ∧ ok (fun i => (r i).2.1) ∧
      (fun i => (r i).2.2) ∈ X then fun i => (h.choose i).2.1 else default }

/-- Take a program `p` with `b` batches that an adversary `A` with `q` queries in `d` layers and `h` classical queries plays,
any number of users, homes that no three share, and tests that the keys pass with chance at most `η` at each point. The
claim `C` holds of the gap between the two games, the finders' chances and the number `r` of pairs with one home. -/
def Mode.Each (η : ℝ)
    (C : (q d h b r : ℕ) → (gap : ℝ) → (finds : (t : ℕ) → Set (Fin t → Hv) → ℝ) → (beside : ℝ) → Prop) : Prop :=
  ∀ (Us T Z G α : Type) (U : T → Type) (RG : G → Type) [Fintype Us] [Inhabited Z] (home : Us → Z)
    (test : Option (Us → Ky) → (x : T) → U x) (ρ : (x : G) → PMF (RG x)) (p : Prog (Ask M Us T Z G) (Ask.Reply Hv U RG) α)
    (A : Attacker Unit (Ask M Us T Z G) (Ask.Reply Hv U RG) α) (q d h b : ℕ) V, ¬ Triple home →
    (∀ x, Core.mass (unif _) {s | test (some s) x ≠ test none x} ≤ η) → A.Caps Ask.oracle 1 q d h → Same p (A.shadow ()) →
    Law.Calls (!·.oracle) p b →
    let finds {t} ok X := found (t := t) ρ ok X ((finder F test Q home ok X A).shadow ())
    C q d h b (pairs home).card |chance F test ρ Q home true p V - chance F test ρ Q home false p V|
      (fun _ => finds Injective) (finds (Beside home) (F.Crowd 2))
/-- At most `Q` users get uniform public seeds among `S` or more, which name their homes. For each program that is counted
at all seeds, the gap is at most `bound W`, where `W` counts rounds of either kind, the users' calls of `H` and `t` more. -/
def Mode.Secure (t S : ℕ) (η : ℝ) (bound : ℝ → ℝ) : Prop :=
  ∀ (Us Sd T Z G α : Type) (U : T → Type) (RG : G → Type) [Fintype Us] [Fintype Sd] [Nonempty Sd] [Inhabited Z] (pt : Sd ↪ Z)
    (test : Option (Us → Ky) → (x : T) → U x) (ρ : (x : G) → PMF (RG x))
    (p : (Us → Sd) → Prog (Ask M Us T Z G) (Ask.Reply Hv U RG) α) (q d h b : ℕ) V, Fintype.card Us ≤ Q → S ≤ Fintype.card Sd →
    (∀ x, Core.mass (unif _) {s | test (some s) x ≠ test none x} ≤ η) →
    (∀ w, Counted Ask.oracle Ask.oracle 1 q d h (p w) ∧ Law.Calls (!·.oracle) (p w) b) →
    let drawn real := (∑ w, chance F test ρ Q (pt ∘ w) real (p w) V) / Fintype.card (Us → Sd)
    |drawn true - drawn false| ≤ bound (work q (max d b) (h + Q + t))

/-! ## Claims -/
/-- A finder has the adversary's queries and layers, and `Q` more classical calls. -/
def Counts : Prop := ∀ (K Ky Hv Us T Z G α : Type) (M : K → Type) (U : T → Type) (RG : G → Type) [Fintype K]
  [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] [Inhabited Z] (F : Mode M Ky Hv) test Q home t ok X
  (A : Attacker Unit (Ask M Us T Z G) (Ask.Reply Hv U RG) α) q d h,
  A.Caps Ask.oracle 1 q d h → (finder (t := t) F test Q home ok X A).Caps (fun _ => true) 1 q d (h + Q)
/-- A claim on each mode, with `N` keys and `μ ≥ 2` calls allowed on one input. -/
def EachMode (C : ∀ {K Ky Hv : Type} {M : K → Type} [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] [Fintype Ky]
    [Nonempty Ky] [Fintype Hv] [Nonempty Hv], Mode M Ky Hv → (Q μ : ℕ) → (N γ δ : ℝ) → Prop) : Prop :=
  ∀ (K Ky Hv : Type) (M : K → Type) [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] [Fintype Ky] [Nonempty Ky]
    [Fintype Hv] [Nonempty Hv] (F : Mode M Ky Hv) (Q μ : ℕ) (γ δ : ℝ), 2 ≤ μ → 0 ≤ γ → F.Apart γ → F.Close δ →
    C F Q μ (Fintype.card Ky) γ δ
/-- The bound with the chances of three finders. Tests up to `η = 2 μ/N`, such as those of a key, add nothing. The third
finder needs a lucky answer (the planting lemma). -/
def Finders : Prop := EachMode fun F Q μ N γ δ => F.Each Q (2 * μ / N) fun q d h b r gap finds beside =>
  gap ≤ √(8 * μ * work q (max d b) h / N) + 3 * Q * μ / N + Q ^ 2 * γ + finds _ (F.Crowd (μ + 1)) + finds _ F.Twin + beside ∧
  beside ≤ work q d (h + Q + 2) * (r * δ)
/-- The value with densities, where `r` pairs of users share a home. -/
def Mode.value (μ : ℕ) (N γ δ r W : ℝ) : ℝ := √(8 * μ * W / N) + 3 * Q * μ / N + Q ^ 2 * γ +
  W ^ (μ + 1) * Core.mass (unif _) (F.Crowd (μ + 1)) + W ^ 2 * Core.mass (unif _) F.Twin + W * (r * δ)
/-- The bound with densities, for fixed homes and for drawn seeds. -/
def Densities : Prop := EachMode fun F Q μ N γ δ =>
  (F.Each Q (2 * μ / N) fun q d h b r gap _ _ => gap ≤ F.value Q μ N γ δ r (work q (max d b) (h + Q + (μ + 1 : ℕ)))) ∧
  ∀ S, 0 < S → F.Secure Q (μ + 1) S (2 * μ / N) fun W => F.value Q μ N γ δ (Q ^ 2 / S) W + Q ^ 3 / S ^ 2

section
variable [AddCommGroup Ky]
/-- `P(u + inn k) + out k`, for the permutation `k₀` of the family and a hashed block `u`. -/
def ascon (k₀ : K) (inn out : Ky →+ M k₀) (hi : Injective inn) (ho : Injective out) : Mode M Ky (M k₀) :=
  ⟨fun _ => k₀, fun u k => u + inn k, fun _ => out, fun u => (add_right_injective u).comp hi, fun _ => ho⟩
/-- `E_a(k + b) + k` for a hashed pair `(a, b)`, where `e` names the cipher's keys in the family and `j` reads blocks. -/
def aes {A : Type} (e : A ↪ K) (j : ∀ a, Ky ≃+ M (e a)) : Mode M Ky (A × Ky) :=
  ⟨fun v => e v.1, fun v k => j _ (k + v.2), fun _ k => j _ k, fun v => (j _).injective.comp (add_left_injective v.2),
    fun _ => (j _).injective⟩
end
/-- The bound for both modes. -/
def page (W : ℝ) : ℝ := √(16 * W / 2 ^ 128) + (W / 2 ^ 128) ^ 3 + 1 / 2 ^ 60
/-- **Ascon mode.** A 320-bit permutation, 128-bit keys and seeds, and `2^64` public keys and evaluations in all. -/
def Ascon : Prop := ∀ (K Ky : Type) (M : K → Type) [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)]
  [Fintype Ky] [AddCommGroup Ky] (k₀ : K) (inn out : Ky →+ M k₀) hi ho (Q : ℕ), Fintype.card Ky = 2 ^ 128 →
  Fintype.card (M k₀) = 2 ^ 320 → Q ≤ 2 ^ 64 → (ascon k₀ inn out hi ho).Secure Q 3 (2 ^ 128) (4 / 2 ^ 128) page
/-- The value for a 128-bit `a` that `μ` calls may share. -/
def narrow (Q μ : ℕ) (W : ℝ) : ℝ := √(8 * μ * W / 2 ^ 128) + 2 ^ 128 * (W / 2 ^ 128) ^ (μ + 1) + (W / 2 ^ 128) ^ 2 +
  3 * Q * μ / 2 ^ 128 + W / 2 ^ 128 * (Q ^ 2 / 2 ^ 128) + Q ^ 3 / 2 ^ 256
/-- **AES mode.** With a 192-bit `a` the value is the same. With a 128-bit `a`, `μ` calls may share it. -/
def Aes : Prop := ∀ (K Ky A : Type) (M : K → Type) [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)]
  [Fintype Ky] [AddCommGroup Ky] [Fintype A] [Nonempty A] (e : A ↪ K) (j : ∀ a, Ky ≃+ M (e a)) (Q : ℕ),
  Fintype.card Ky = 2 ^ 128 →
  (Fintype.card A = 2 ^ 192 → Q ≤ 2 ^ 64 → (aes e j).Secure Q 3 (2 ^ 128) (4 / 2 ^ 128) page) ∧
  (Fintype.card A = 2 ^ 128 → ∀ μ : ℕ, 2 ≤ μ → (aes e j).Secure Q (μ + 1) (2 ^ 128) (2 * μ / 2 ^ 128) (narrow Q μ))
def Claim : Prop := Select ∧ Counts ∧ Finders ∧ Densities ∧ Ascon ∧ Aes
end Vrf.Qrom.Modes
