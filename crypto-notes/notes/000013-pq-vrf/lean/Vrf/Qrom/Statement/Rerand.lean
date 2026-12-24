import Common.Tools.Subgaussian
import Vrf.Core.Statement.Problems
import Vrf.Qrom.Statement.Counted
/-! # LWE rerandomises

A scheme hashes an input `x` to `y = H(x)`, and uses the secret value `w = ⟨y, k⟩` only through `g x y w`. The player `D` is all that
surrounds these two oracles: an attacker inside the scheme's code (`Vrf.Qrom.Enters`), whose further oracles and messages
`Q` go to an environment `E`. The reduction answers each point from a subset sum of `m` plain samples.

With classical requests each sign of the advantage has its own reduction. Requests count among the
classical calls. With requests in superposition the share `β` of bad keys is a term. Limits: gates are not counted, so a use
must show short programs for `g`, the coin's maps and the test of `fragile`, which the reduction runs at each call, and a PRF or
an independent family for its oracle. -/
noncomputable section
namespace Vrf.Qrom.Rerand
open Classical Common Quantum Vrf.Core

/-- Samples are pairs `(b, dot k b + e)` in `B × V`. A coin in `C` turns a sum of samples into a hash value in `Y` and a guess in `W` of its
secret value: the identity in `Page`, a change of modulus in d-lattice. `χ` draws the key, what the player is shown of it
(a public key) and the noise, and `μ` what the player is shown in the ideal game. -/
structure Setting where
  (K I B V C Y W X Z : Type) (m : ℕ)
  [gB : AddCommGroup B] [gV : AddCommGroup V] [fB : Fintype B] [fV : Fintype V] [fC : Fintype C] [nC : Nonempty C]
  [fY : Fintype Y] [nY : Nonempty Y] [fW : Fintype W] [nW : Nonempty W]
  (χ : PMF (K × I × (Fin m → V))) (μ : PMF I) (dot : K → B →+ V)
  (hash : C → B → Y) (guess : C → B × V → W) (value : K → Y → W)
  (g : X → Y → W → Z) (fragile : X → Y → W → Prop) (near : W → W → Prop)
attribute [instance] Setting.gB Setting.gV Setting.fB Setting.fV Setting.fC Setting.nC Setting.fY Setting.nY Setting.fW Setting.nW
/-- A call of `H`, or a request. -/
inductive Ask (X : Type) | hash (x : X) | request (x : X)
def isRequest {Q X : Type} : Q ⊕ Ask X → Bool | .inr (.request _) => true | _ => false
namespace Setting
variable (S : Setting) {Q : Type} {R : Q → Type} (E : Env Q R)
abbrev Reply : Ask S.X → Type | .hash _ => S.Y | .request _ => S.Z
abbrev Player (R : Q → Type) := S.I → Prog (Q ⊕ Ask S.X) (Two R S.Reply) Prop
abbrev Samples := Fin S.m → S.B × S.V

/-! ## The games and the problem -/
/-- `H` is a random oracle, and a request uses the true value. -/
def real (D : S.Player R) : ℝ := E.Pr do
  let s ← sample S.χ
  aside (fun _ : S.X => unif S.Y) <| (D s.2.1).via fun
    | .inl y => call (R := Two R _) (.inl y)
    | .inr (.hash x) => call (R := Two R _) (.inr x)
    | .inr (.request x) => (fun y => S.g x y (S.value s.1 y)) <$> call (R := Two R fun _ => S.Y) (.inr x)
/-- A request uses a second random oracle in place of the value. -/
def ideal (D : S.Player R) : ℝ := E.Pr do
  let i ← sample S.μ
  let T := Two R (Two (fun _ : S.X => S.Y) fun _ : S.X => S.W)
  aside (fun | .inl _ => unif S.Y | .inr _ => unif S.W) <| (D i).via (R' := T) fun
    | .inl y => call (R := T) (.inl y)
    | .inr (.hash x) => call (R := T) (.inr (.inl x))
    | .inr (.request x) => do pure (S.g x (← call (R := T) (.inr (.inl x))) (← call (R := T) (.inr (.inr x))))
def noisy (k : S.K) (b : Fin S.m → S.B) (e : Fin S.m → S.V) : S.Samples := fun n => (b n, S.dot k (b n) + e n)
/-- The signed advantage against `m` plain samples, given classically, beside the shown value. -/
def lwe (P : S.I × S.Samples → Prog Q R Prop) : ℝ :=
  tell E (sample do let s ← S.χ; let b ← unif (Fin S.m → S.B); pure (s.2.1, S.noisy s.1 b s.2.2))
    (sample do pure (← S.μ, ← unif S.Samples)) P

/-! ## The reductions -/
/-- A cell of the private random oracle: a subset of the samples and a coin. -/
abbrev Cell := (Fin S.m → Bool) × S.C
/-- The pair `(H(x), w′)` from the cell of `x`: at most `m` additions in `B × V`. -/
def pair (t : S.Samples) (u : S.Cell) : S.Y × S.W :=
  let p := ∑ n, if u.1 n then t n else 0
  (S.hash u.2 p.1, S.guess u.2 p)
/-- The reduction holds the samples and one bit, and makes one call for each call. If `stop` is `some v`, it notes whether a request
met a fragile guess, and then says `v`. If `stop` is `none`, it notes nothing. Else it repeats the player's verdict. -/
def reduction (R : Q → Type) (stop : Option Prop) : Layer S.I (Two R S.Reply) Prop (S.I × S.Samples) R Prop where
  σ := S.Samples × Prop
  Z := S.X
  V _ := S.Cell
  ν _ := unif S.Cell
  first i := pure (i.1, i.2, False)
  host
    | .inl y, s => (·, s) <$> call (R := Two R _) (.inl y)
    | .inr (.hash x), s => (fun u => ((S.pair s.1 u).1, s)) <$> call (R := Two R fun _ => S.Cell) (.inr x)
    | .inr (.request x), s => (fun u => let p := S.pair s.1 u
        (S.g x p.1 p.2, stop.elim s fun _ => (s.1, s.2 ∨ S.fragile x p.1 p.2))) <$> call (R := Two R fun _ => S.Cell) (.inr x)
  last a s := pure (if s.2 then stop.getD a else a)

/-! ## Premises -/
/-- The coin carries uniform pairs to uniform pairs. Near values give one answer, unless the guess (or the true value, if
`all` holds) is fragile. The guess from real samples and a uniform cell is near the true value, but for a chance `τ`. -/
structure Sound (all : Bool) (τ : ℝ) : Prop where
  exact : (unif (S.C × S.B × S.V)).map (fun u => (S.hash u.1 u.2.1, S.guess u.1 u.2)) = unif (S.Y × S.W)
  steady : ∀ x y w w', S.near w w' → ¬ S.fragile x y (if all then w else w') → S.g x y w = S.g x y w'
  tail : Core.mass (do let s ← S.χ; let b ← unif (Fin S.m → S.B); let u ← unif S.Cell; pure (s.1, S.pair (S.noisy s.1 b s.2.2) u))
    {r | ¬ S.near (S.value r.1 r.2.1) r.2.2} ≤ τ
/-- The fragile set has density at most `η`, at each input and hash value. -/
def Rare (η : ℝ) : Prop := 0 ≤ η ∧ ∀ x y, Core.mass (unif S.W) {w | S.fragile x y w} ≤ η
/-- But for a share `β` of the keys, the true value at a uniform hash value is fragile with a chance at most `η`. -/
def RareAtKeys (η β : ℝ) : Prop := 0 ≤ η ∧
  Core.mass S.χ {s | ∃ x, η < Core.mass (unif S.Y) {y | S.fragile x y (S.value s.1 y)}} ≤ β
/-- The calls that may be made in superposition: those of `E` that `a` marks, `H`, and requests if `all` holds. -/
def marks (a : Q → Bool) (all : Bool) : Q ⊕ Ask S.X → Bool | .inl y => a y | .inr (.hash _) => true | .inr (.request _) => all
abbrev Circuit (R : Q → Type) := Attacker S.I (Q ⊕ Ask S.X) (Two R S.Reply) Prop
/-- A quantum attacker plays `D`, with `q` queries in `d` rounds, each of which makes at most `j` calls of `H` or requests, and `c`
classical calls of `H` and requests together. -/
def Fits (D : S.Player R) (a : Q → Bool) (all : Bool) (j q d c : ℕ) : Prop := ∀ i, Counted (S.marks a all) Sum.isRight j q d c (D i)
/-- The same counts on a named circuit. -/
def Keeps (A : S.Circuit R) (a : Q → Bool) (all : Bool) (j q d c : ℕ) : Prop :=
  A.Within Sum.isRight (Reads (S.marks a all) Sum.isRight · j) q d c
/-- At most `n` requests. -/
def Requests (D : S.Player R) (n : ℕ) : Prop := ∀ i, Law.Calls isRequest (D i) n
/-- The mean distance of a subset sum from uniform is at most this (leftover hash lemma). -/
def leftover : ℝ := √(Fintype.card (S.B × S.V) / 2 ^ S.m) / 2
end Setting
/-- The price of samples within `ε` at every point. -/
def loss (j q d c ε : ℝ) : ℝ := 2 * (c * ε + 2 * √(j * q * d * ε))
/-- Where it has content, the price is at most `2 √(W ε)`. -/
def Priced : Prop := ∀ j q d c ε : ℝ, 0 ≤ c → 0 ≤ ε → min (loss j q d c ε) 2 ≤ 2 * √(work (j * q) d c * ε)
/-- A claim on each setting, environment of tables and quantum player. -/
def Each (all : Bool) (P : ∀ (S : Setting) {Q : Type} {R : Q → Type}, Env Q R → S.Player R → (loss : ℝ → ℝ) → Prop) : Prop :=
  ∀ (S : Setting) (Q : Type) (R : Q → Type) (E : Env Q R) a (D : S.Player R) (j q d c : ℕ), Tabled E a → S.Fits D a all j q d c →
    P S E D (loss j q d c)

/-! ## Claims with free parameters -/
/-- **Classical requests,** both signs. -/
def Classical : Prop := Each false fun S _ R E D loss => ∀ τ η n, S.Sound false τ → S.Rare η → S.Requests D n →
  let e := n * η + loss (S.leftover + τ) + loss S.leftover
  S.real E D - S.ideal E D ≤ S.lwe E ((S.reduction R (some True)).run D) + e ∧
  S.ideal E D - S.real E D ≤ -S.lwe E ((S.reduction R (some False)).run D) + e
/-- **Requests in superposition.** -/
def Superposed : Prop := Each true fun S _ R E D loss => ∀ τ η β, S.Sound true τ → S.RareAtKeys η β →
  |S.real E D - S.ideal E D - S.lwe E ((S.reduction R none).run D)| ≤ β + loss (η + S.leftover + τ) + loss S.leftover
/-- **The reductions are circuits** with the player's slots and rounds, `j` calls of the private oracle in a routine and `c` classical ones.
A mark `b` on calls below keeps its count `h`. The last clause counts the reduction's code around any player that fits. -/
def Lifted : Prop := ∀ (S : Setting) (Q : Type) (R : Q → Type) a all stop (j q d c : ℕ), (all = true → stop = none) →
  let L := S.reduction R stop; let below := Sum.elim a fun _ => true
  (∀ A : S.Circuit R, S.Keeps A a all j q d c → (A.through L).Within Sum.isRight (Reads below Sum.isRight · j) q d c ∧
    (∀ b h, (∀ i, (A.tree i).Live (Sum.elim b fun _ => false) A.start h) →
      ∀ i, ((A.through L).tree i).Live (Sum.elim b fun _ => false) A.start h) ∧
    ∀ i, Same (L.run A.shadow i) (aside L.ν ((A.through L).shadow i))) ∧
  ∀ D, S.Fits D a all j q d c → ∀ i, let p := (D i.1).serve L.host (i.2, False) >>= fun r => L.last r.1 r.2
    Counted below Sum.isRight j q d c p ∧ L.run D i = aside L.ν p
/-- The counts of `Caps` give `Keeps`, with the `n` classical requests added, and `Keeps` gives `Fits`. -/
def Usual : Prop := ∀ (S : Setting) (Q : Type) (R : Q → Type) a (A : S.Circuit R) (j q d h n : ℕ),
  (A.Caps (S.marks a false) j q d h → S.Requests A.shadow n → S.Keeps A a false j q d (h + n)) ∧
  (A.Caps (S.marks a true) j q d h → S.Keeps A a true j q d h) ∧ ∀ all, S.Keeps A a all j q d h → S.Fits A.shadow a all j q d h

/-! ## Module-LWE -/
/-- The setting's problem is module-LWE with `r + m` samples, of which the first `r` are shown through `π₀` (d-lattice: the last part of the
public key) and each other through the onto map `π` (all of it, or some coefficients). -/
def Module : Prop := ∀ (A T V C Y W X Z Q : Type) (R : Q → Type) [CommRing A] [Fintype A] [AddCommGroup V] [Fintype V] [Fintype C]
  [Nonempty C] [Fintype Y] [Nonempty Y] [Fintype W] [Nonempty W] (k r m : ℕ) (χ : PMF (Fin k → A)) (ψ : PMF (Fin (r + m) → A))
  (π₀ : (Fin r → A) → T) (π : A →+ V) hash guess value g fragile near (E : Env Q R) P, Function.Surjective π →
  let top (u : Fin (r + m) → A) := π₀ fun i => u (.castAdd m i); let low (u : Fin (r + m) → A) (n : Fin m) := π (u (.natAdd r n))
  let S : Setting := {
    K := Fin k → A, I := Matrix (Fin r) (Fin k) A × T, B := Fin k → A, V, C, Y, W, X, Z, m, hash, guess, value, g, fragile, near
    χ := do let s ← χ; let e ← ψ; let M ← unif (Matrix (Fin r) (Fin k) A)
            pure (s, (M, π₀ (M.mulVec s + fun i => e (.castAdd m i))), low e)
    μ := do pure (← unif _, π₀ (← unif _))
    dot s := π.comp (dotProductBilin A A s).toAddMonoidHom }
  S.lwe E P = mlweShown E χ ψ (fun u => (top u, low u)) fun z =>
    P ((z.1.submatrix (.castAdd m) id, z.2.1), fun n => (z.1 (.natAdd r n), z.2.2 n))

/-! ## The form in numbers -/
/-- The plain setting: no coin, the value is `dot k y`, noise is the image under `ι` of `c` integers, and near values differ by at most
`bound` in each of them. -/
def page {K I B V X Z : Type} [AddCommGroup B] [AddCommGroup V] [Fintype B] [Fintype V] {m c : ℕ} (ι : (Fin c → ℤ) →+ V)
    (χ : PMF (K × I × (Fin m → Fin c → ℤ))) (μ : PMF I) (dot : K → B →+ V) (g : X → V → Z) (fragile : X → V → Prop) (bound : ℝ) :
    Setting := {
  K, I, B, V, C := Unit, Y := B, W := V, X, Z, m, μ, dot, χ := χ.map fun s => (s.1, s.2.1, fun n => ι (s.2.2 n))
  hash _ := id, guess _ := Prod.snd, value k := dot k, g x _ := g x, fragile x _ := fragile x
  near w w' := ∃ δ, (∀ i, |(δ i : ℝ)| ≤ bound) ∧ w' = w + ι δ }
/-- **Rerandomisation,** at work up to `2^128`. The noise has the variance proxy `σ²`, as independent subgaussian coordinates do
(`Common.Subgaussian.Proxy1.pi`). With requests in superposition, `β` is the share of keys at which `dot k` is not onto. -/
def Page : Prop := ∀ (K I B V X Z Q : Type) (R : Q → Type) [AddCommGroup B] [AddCommGroup V] [Fintype B] [Fintype V] (L c : ℕ)
  (ι : (Fin c → ℤ) →+ V) (χ : PMF (K × I × (Fin (L + 512) → Fin c → ℤ))) μ (dot : K → B →+ V) (g : X → V → Z) fragile (σ η : ℝ),
  let bound := 20 * σ * √(L + 512); let S := page ι χ μ dot g fragile bound
  Fintype.card (B × V) ≤ 2 ^ L → c ≤ 2 ^ 10 → 0 < σ → 0 ≤ η →
  Subgaussian.Proxy χ (fun s (i : Fin (L + 512) × Fin c) => s.2.2 i.1 i.2) (σ ^ 2) →
  (∀ x w δ, ¬ fragile x w → (∀ i, |(δ i : ℝ)| ≤ bound) → g x (w + ι δ) = g x w) →
  (∀ x, Core.mass (unif V) {w | fragile x w} ≤ η) →
  ∀ (E : Env Q R) a (A : S.Circuit R) (q d h : ℕ), Tabled E a → let D := A.shadow
  (∀ n : ℕ, A.Caps (S.marks a false) 1 q d h → S.Requests D n → work q d (h + n) ≤ 2 ^ 128 →
    S.real E D - S.ideal E D ≤ S.lwe E ((S.reduction R (some True)).run D) + n * η + 1 / 2 ^ 60 ∧
    S.ideal E D - S.real E D ≤ -S.lwe E ((S.reduction R (some False)).run D) + n * η + 1 / 2 ^ 60) ∧
  ∀ β, A.Caps (S.marks a true) 1 q d h → work q d h ≤ 2 ^ 128 → Core.mass χ {s | ¬ Function.Surjective (dot s.1)} ≤ β →
    |S.real E D - S.ideal E D - S.lwe E ((S.reduction R none).run D)| ≤ β + 2 * √(work q d h * η) + 1 / 2 ^ 60
def Claim : Prop := Priced ∧ Classical ∧ Superposed ∧ Lifted ∧ Usual ∧ Module ∧ Page
end Vrf.Qrom.Rerand
