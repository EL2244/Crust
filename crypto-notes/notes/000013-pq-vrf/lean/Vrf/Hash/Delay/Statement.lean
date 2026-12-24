import Vrf.Qrom.Statement.Counted
import Quantum.Textbook.Statement
/-! # Delayed programming

Honest parties hold finitely many values. Each is a uniform secret, or the hash at a point built from earlier values, which
may be cut short there. Any number of *tips*, such as outputs on all messages, are hashes at points built from these values.
In the real game the hash is a random oracle. In the ideal game all values and tips are drawn uniform and apart from the
oracle, and a point is programmed only once the values inside it are known. A program, such as the code of a game around an attacker,
calls the oracle, shows values as requests arrive, and reads tips. `Close p p' x e` of note 000001 says that p and p' differ by at
most x + e, and their roots by at most x once e is added under the root. -/
noncomputable section
namespace Vrf.Hash.Delay
open Classical Common Quantum Quantum.Textbook Function

/-- Values are named by ι and tips by κ. `ins n` are the values inside the point of n, `pub` those that count as known from
the start, and `good` says that no two honest values coincide in a way that matters. -/
structure Family (X ι κ Y : Type) where
  (hashed : ι → Prop) (rank : ι → ℕ) (ins : ι ⊕ κ → Set ι) (point : ι ⊕ κ → (ι → Y) → X) (pub : Set ι) (good : (ι → Y) → Prop)
inductive Call (X ι κ : Type) | ask (x : X) | «show» (i : ι) | tip (k : κ)
/-- The calls that count, and those that may be made in superposition. -/
abbrev Call.asks {X ι κ : Type} : Call X ι κ → Bool := (· matches .ask _)
abbrev Call.still {X ι κ : Type} : Call X ι κ → Bool := fun c => !c matches .show _
/-- The values w on the set K and u elsewhere. -/
def mix {ι Y : Type} (K : ι → Prop) (w u : ι → Y) (i : ι) : Y := if K i then w i else u i

namespace Family
variable {X ι κ Y I Q α β : Type} {R : Q → Type} (F : Family X ι κ Y)
/-- The names that have a point. -/
def Live : ι ⊕ κ → Prop | .inl i => F.hashed i | .inr _ => True
/-- What the shown values S give away: themselves, and each hash of known values. -/
inductive Known (S : Set ι) : ι → Prop
  | pub {i} : i ∈ F.pub → Known S i
  | shown {i} : i ∈ S → Known S i
  | hash {i} : F.hashed i → (∀ j ∈ F.ins (.inl i), Known S j) → Known S i
/-- All values inside the point of n are known. -/
def Open (S : Set ι) (n : ι ⊕ κ) : Prop := ∀ j ∈ F.ins n, F.Known S j
/-- v holds the values that the secrets s give under the hash g. -/
def Solves (g : X → Y) (s v : ι → Y) : Prop := ∀ i, v i = if F.hashed i then g (F.point (.inl i) v) else s i
/-- The answers of the real game under the hash g, when the values are v. -/
def table (g : X → Y) (v : ι → Y) : Call X ι κ → Y | .ask x => g x | .show i => v i | .tip k => g (F.point (.inr k) v)
variable [Fintype ι] [Fintype Y] [Nonempty Y]
/-- ε bounds the chance that values coincide. Given all known values, a point holds an unknown one with chance at most δ. -/
structure Ok (ε δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  reads : ∀ n v v', (∀ j ∈ F.ins n, v j = v' j) → F.point n v = F.point n v'
  below : ∀ i, F.hashed i → ∀ j ∈ F.ins (.inl i), F.rank j < F.rank i
  apart : ∀ v n n', F.good v → F.Live n → F.Live n' → F.point n v = F.point n' v → n = n'
  rare : pr (unif (ι → Y)) (¬ F.good ·) ≤ ε
  hidden : ∀ S w x, pr (unif (ι → Y)) (fun u => let v := mix (F.Known S) w u
    F.good v ∧ ∃ n, F.Live n ∧ ¬ F.Open S n ∧ F.point n v = x) ≤ δ

/-- The same condition, where it is only asked of values that meet `calm`, such as salts that differ. -/
def Hidden (calm : (ι → Y) → Prop) (δ : ℝ) : Prop := 0 ≤ δ ∧ ∀ S w x, pr (unif (ι → Y)) (fun u => let v := mix (F.Known S) w u
  F.good v ∧ calm v ∧ ∃ n, F.Live n ∧ ¬ F.Open S n ∧ F.point n v = x) ≤ δ

/-- A run ends with the result, the shown names and all values. -/
abbrev End (ι Y α : Type) := α × Set ι × (ι → Y)
/-- The values from the secrets s: the hashes in the order of their ranks. -/
def values (s : ι → Y) : Program X Y (ι → Y) :=
  ((Finset.univ.filter F.hashed).toList.mergeSort fun i j => F.rank i ≤ F.rank j).foldlM
    (fun v i => update v i <$> call (F.point (.inl i) v)) s
def answer (v : ι → Y) : Call X ι κ → Set ι → Program X Y (Y × Set ι)
  | .ask x, S => (·, S) <$> call x
  | .show i, S => pure (v i, insert i S)
  | .tip k, S => (·, S) <$> call (F.point (.inr k) v)
/-- **The real game.** -/
def real (p : Program (Call X ι κ) Y α) : PMF (End ι Y α) := random do
  let v ← F.values (← sample (unif (ι → Y))); (fun r => (r.1, r.2, v)) <$> p.serve (F.answer v) ∅
/-- The ideal oracle after the values S are shown. Its own table is on X, and that of the tips on κ. -/
def read (w : ι → Y) (S : Set ι) (x : X) : Program (X ⊕ κ) Y Y :=
  if h : ∃ n, F.Live n ∧ F.Open S n ∧ F.point n w = x then h.choose.elim (fun i => pure (w i)) fun k => call (.inr k)
  else call (.inl x)
def delayed (w : ι → Y) : Call X ι κ → Set ι → Program (X ⊕ κ) Y (Y × Set ι)
  | .ask x, S => (·, S) <$> F.read w S x
  | .show i, S => pure (w i, insert i S)
  | .tip k, S => (·, S) <$> call (.inr k)
/-- **The ideal game.** -/
def ideal (p : Program (Call X ι κ) Y α) : PMF (End ι Y α) := random do
  let w ← sample (unif (ι → Y)); (fun r => (r.1, r.2, w)) <$> p.serve (F.delayed w) ∅
end Family

/-- A claim on each family. -/
def Each (P : ∀ {X ι κ Y : Type} [Fintype ι] [Fintype Y] [Nonempty Y], Family X ι κ Y → ℝ → ℝ → Prop) : Prop :=
  ∀ (X ι κ Y : Type) [Fintype ι] [Fintype Y] [Nonempty Y] (F : Family X ι κ Y) ε δ, F.Ok ε δ → P F ε δ
/-- **The lemma.** The program makes h classical asks, among them those that verify what an attacker presents, and q queries in d
layers of j asks each. Shows and tips are free. The event E may read the shown names and all values. -/
def Delays : Prop := Each fun {X ι κ Y} _ _ _ F ε δ => ∀ (α : Type) (p : Program (Call X ι κ) Y α) (j q d h : ℕ) E,
  Qrom.Counted Call.still Call.asks j q d h p →
  Close (pr (F.real p) E) (pr (F.ideal p) E) (2 * √(j * q * d * δ)) (h * δ + ε)
/-- The same for events that ask for calm values. The chance that values are not calm is then not paid. -/
def DelaysOn : Prop := Each fun {X ι κ Y} _ _ _ F ε _ => ∀ calm δ, F.Hidden calm δ → ∀ (α : Type) (p : Program (Call X ι κ) Y α)
  (j q d h : ℕ) (E : Family.End ι Y α → Prop), (∀ r, E r → calm r.2.2) → Qrom.Counted Call.still Call.asks j q d h p →
  Close (pr (F.real p) E) (pr (F.ideal p) E) (2 * √(j * q * d * δ)) (h * δ + ε)
/-- In the ideal game the unknown values are independent of all else, for any program: an event that is rare over them, given
the result and the known values, is rare. -/
def Unseen : Prop := Each fun {X ι κ Y} _ _ _ F _ _ => ∀ (α : Type) (p : Program (Call X ι κ) Y α) (E : Family.End ι Y α → Prop) (γ : ℝ),
  (∀ a S w, pr (unif (ι → Y)) (fun u => E (a, S, mix (F.Known S) w u)) ≤ γ) → pr (F.ideal p) E ≤ γ
/-- Under a fixed hash the secrets give one list of values, and `values` computes it. -/
def Computes : Prop := Each fun {X ι _ Y} _ _ _ F _ _ => ∀ (g : X → Y) (s : ι → Y),
  (∃! v, F.Solves g s v) ∧ ∀ v, F.Solves g s v → fixed g (F.values s) = .pure v
/-- A scheme's own game p' on the oracle is the real game of p, if the two agree under each fixed hash. `sol g s` are the values
of the secrets s. -/
def Ties : Prop := Each fun {X ι κ Y} _ _ _ F _ _ => ∀ (α : Type) (p : Program (Call X ι κ) Y α) (p' : Program X Y α)
  (sol : (X → Y) → (ι → Y) → ι → Y), (∀ g s, F.Solves g s (sol g s)) →
  (∀ g, fixed g p' = (unif (ι → Y)).bind fun s => fixed (F.table g (sol g s)) p) → random p' = (F.real p).map Prod.fst
def Claim : Prop := Delays ∧ DelaysOn ∧ Unseen ∧ Computes ∧ Ties
end Vrf.Hash.Delay
