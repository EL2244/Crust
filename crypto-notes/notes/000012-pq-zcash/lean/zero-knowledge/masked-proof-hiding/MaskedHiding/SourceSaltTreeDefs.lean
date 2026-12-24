import MaskedHiding.OracleAlgorithmDefs
import MaskedHiding.WitnessGameDefs
import Reproof.TreeHedgeModel
/-! Sources, salt trees, retries.  DEFINITIONS ONLY. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

section trees
variable {W Ω Msg Val Nn Sn St Wd A V Z Rc B L : Type} {Nd : ℕ → Type} [AddCommGroup A] [AddCommGroup V]
  [AddCommGroup L] [LinearOrder Nn] [Fintype (Nd 0)] (I : Iop W Ω Msg Val Nn Sn St (Nd 0) A V)
  (K : Hsh Msg Val Nn St Wd (Nd 0) A V Z Rc) (G : Forest Nd B L V Z)

def Iop.opened (ms : List Msg) : Finset (Nd 0) := univ.filter fun j => I.opens ms j ≠ none
/-- the one value r of the top digests through which coins read the trees, and the digests beside the paths of J -/
def rootOf (r : (Nd G.i₀ → Z) → Z) (d : Nd 0 → Z) : Z := r (G.up d G.i₀)
def sides (d : Nd 0 → Z) (J : Finset (Nd 0)) (i : ℕ) (n : Nd i) : Option Z :=
  if G.Side J i n then some (G.up d i n) else none

/-- Message n₁ opens at most t columns, once.  Calls before it read the digests through one value, which
rt makes from the key, the first message and the top digests; later calls and the shown record read that
value and the paths. -/
structure Treed (rt : (V →+ A) → Option Msg → (Nd G.i₀ → Z) → Z) (n₁ t : ℕ) : Prop where
  few : ∀ w ω cs, (I.opened ((I.P w).view ω cs)).card ≤ t
  once : ∀ w ω c cs, n₁ ≤ cs.length → I.opened ((I.P w).view ω (c :: cs)) = I.opened ((I.P w).view ω cs)
  early : ∀ T d d' ms o o', ms.length ≤ n₁ →
    rootOf G (rt T ms.getLast?) d = rootOf G (rt T ms.getLast?) d' → K.ab T d ms o = K.ab T d' ms o'
  late : ∀ T d d' ms o, rootOf G (rt T ms.getLast?) d = rootOf G (rt T ms.getLast?) d' →
    sides G d (I.opened ms) = sides G d' (I.opened ms) →
    K.ab T d ms o = K.ab T d' ms o ∧ ∀ a b, K.out (T, d, ms, a, b, o) = K.out (T, d', ms, a, b, o)

/-- the prover with all salts drawn from σ -/
def prvS (σ : Law (Nd 0 → V)) (O : St × Wd × Sn → Nn → Val) (w : W) : Law (Rc × Unit) :=
  I.key.bind fun T => (I.P w).mask.bind fun ω =>
    σ.map (det I K (I.P w) (fun t as x => (t, I.search as (O x))) () T ω)
end trees

/-- Attempts a, a + 1, ... (k in all): the first one that is not discarded is released.
att i = none: attempt i is discarded. -/
def retryF {R : Type} (att : ℕ → Option R) : ℕ → ℕ → Option (ℕ × R)
  | 0, _ => none
  | k + 1, a => (att a).elim (retryF att k (a + 1)) fun r => some (a, r)

section retry
variable {τ An : Type} (F : τ → List An → τ × Option An) (ok : List An → Prop) (n : ℕ) (t : τ)
/-- the built attempt: n steps with no test, then all tests -/
def lateAtt : Option (τ × List An) := let r := loop F (fun _ => True) n t []
  if ∀ l, l <:+ r.2.1 → l ≠ [] → ok l then some (r.1, r.2.1) else none
/-- it hangs if some step finds no nonce -/
def Hangs : Prop := (loop F (fun _ => True) n t []).2.1.length ≠ n
/-- the early attempt: released if it makes all n steps -/
def earlyAtt : Option (τ × List An) := let r := loop F ok n t []
  if r.2.1.length = n then some (r.1, r.2.1) else none
end retry
end MaskedHiding
