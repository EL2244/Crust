import NashFromLpn.Search.Circuits
import Shared.Cryptography.Efficient

/-!
# Hardness on average passes along a reduction

If the instances `x` are hard, then so are their images `f x`, because a solver for these would solve the originals. The solver
grows by a polynomial, and its probability of success does not change.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography Filter
open Shared (PolyBounded)

variable {X X' X'' : Type} [Coded X] [Coded X'] [Coded X''] {Y : X → Type} {Y' : X' → Type} {Y'' : X'' → Type}
  [∀ x, Coded (Y x)] [∀ x, Coded (Y' x)] [∀ x, Coded (Y'' x)] {Solves : ∀ x, Y x → Prop} {μ : ℕ → Law X}

theorem ReducesTo.trans {Solves' : ∀ x, Y' x → Prop} {Solves'' : ∀ x, Y'' x → Prop} :
    ReducesTo Solves Solves' → ReducesTo Solves' Solves'' → ReducesTo Solves Solves''
  | ⟨f, g, hf, hg, sound⟩, ⟨f', g', hf', hg', sound'⟩ =>
    ⟨fun x => f' (f x), fun x y => g x (g' (f x) y), (hf'.ptime.pull f hf.ptime).polyTime,
      efficient_iff.2 (hg.call PTime.self.weaken (hg'.call hf.ptime.weaken .var)), fun _ _ h => sound _ _ (sound' _ _ h)⟩

/-- A number that is computed in unary from a sample is at most a polynomial in the security parameter. -/
theorem exists_bound_on_samples (sampler : Samplable μ) {k : X → ℕ} (hk : PTime enc k) :
    ∃ b : ℕ → ℕ, PTime enc b ∧ ∀ n, ∀ x ∈ (μ n).support, k x ≤ b n := by
  obtain ⟨r, sample, hr, hsample, eq⟩ := samplable_iff.1 sampler
  obtain ⟨b₀, hb₀, le₀⟩ := (hk.pull _ hsample).pbound.exists_forall_le (by ptime)
  obtain ⟨b, hb, le⟩ := hb₀.exists_ptime
  refine ⟨b, hb, fun n x possible => ?_⟩
  obtain ⟨coins, rfl⟩ := mem_support_law.1 (eq n ▸ possible)
  exact (le₀ ⟨n, coins⟩).trans (le n)

variable {f : X → X'} {g : ∀ x, Y' (f x) → Y x} (hf : PolyTime f) (hg : Efficient g)
include hf hg

/-- One circuit applies `f` to an instance of length at most `S`, runs a solver of size `S`, and applies `g` to its answer. -/
theorem exists_reduction_circuit : ∃ T, PolyBounded T ∧ ∀ S n (A : (Fin n → Bool) → Fin S → Bool), HasCirc A S →
    ∃ C : (Fin S → Bool) → Fin (T S) → Bool, HasCirc C (T S) ∧
      ∀ x y, codeLength x ≤ S → encode y <+: List.ofFn (A (padded n (f x))) →
        codeLength (g x y) ≤ T S ∧ C (padded S x) = padded (T S) (g x y) := by
  -- The first step is given a padded instance.
  let Short (S : ℕ) := {x : X // codeLength x ≤ S}
  have strings : PSpace enc fun S : ℕ => Fin S → Bool := .arrow (.fin .self) (.const Bool)
  have given : PTime (told enc fun S (x : Short S) => padded S x.1) fun q => padded q.1 q.2.1 := PTree.self.snd
  obtain ⟨s, hs, -, forward⟩ := exists_writing_circuit (input := fun S (x : Short S) => padded S x.1)
    (output := fun _ x => f x.1) strings (hf.ptime.pull _ (ptime_of_prefix given fun q => prefix_padded q.2.2))
  -- The last step is also given `S` bits that begin with the code of an answer.
  let Case (S : ℕ) := Σ i : Short S × (Fin S → Bool), {y : Y' (f i.1.1) // encode y <+: List.ofFn i.2}
  have both : PTime (told enc fun S (ω : Case S) => (padded S ω.1.1.1, ω.1.2)) fun q => (padded q.1 q.2.1.1.1, q.2.1.2) :=
    PTree.self.snd
  obtain ⟨t, ht, short, backward⟩ := exists_writing_circuit (input := fun S (ω : Case S) => (padded S ω.1.1.1, ω.1.2))
    (output := fun _ ω => g ω.1.1.1 ω.2.1) (strings.prod strings)
    (hg.call (ptime_of_prefix both.fst fun q => prefix_padded q.2.1.1.2) (ptime_of_prefix both.snd fun q => q.2.2.2))
  refine ⟨fun S => S + s S + t S, polyBounded_of_pbound ((PTime.self.pbound.add hs).add ht), fun S n A small => ?_⟩
  obtain ⟨F, small_F, writes⟩ := forward S n
  obtain ⟨G, small_G, answers⟩ := backward S (S + s S + t S)
  refine ⟨fun u => G (u, A (F u)), (small.comp small_F).share small_G, fun x y fits begins => ?_⟩
  let ω : Case S := ⟨(⟨x, fits⟩, _), y, begins⟩
  exact ⟨(short S ω).trans (Nat.le_add_left ..), (congrArg (fun u => G (_, A u)) (writes ⟨x, fits⟩)).trans (answers ω)⟩

/-- **The images of hard instances are hard.** What counts as a solution of an image may depend on the security parameter. -/
theorem hard_along_reduction {L : Level} [L.IsStandard] {Solves' : ℕ → ∀ x, Y' x → Prop} (sampler : Samplable μ)
    (sound : ∀ᶠ n in atTop, ∀ x ∈ (μ n).support, ∀ y, Solves' n (f x) y → Solves x (g x y))
    (hard : L fun n => HardToSolve Solves (μ n)) : L fun n => HardToSolve (Solves' n) ((μ n).map f) := by
  obtain ⟨b, hb, short⟩ := exists_bound_on_samples sampler PTime.self.codeLength
  obtain ⟨T, hT, circuits⟩ := exists_reduction_circuit hf hg
  obtain ⟨c, le⟩ := hT.exists_le_pow
  refine Level.of_reduces hard (.intro_poly (fun _ _ _ _ _ => HardToSolve.mono) (fun _ _ _ _ _ => HardToSolve.mono)
    (polyBounded_of_pbound hb.pbound) (c + 1) ?_)
  filter_upwards [sound, eventually_ge_atTop 2] with n sound two S large long hard m A small
  obtain ⟨C, small, answers⟩ := circuits S m A small
  replace hard : HardToSolve Solves (μ n) (T S) (1 / S) :=
    hard.mono ((le S (by omega)).trans (Nat.pow_le_pow_right (by omega) c.le_succ))
      (by exact_mod_cast one_div_natCast_le (by omega) (Nat.le_self_pow c.succ_ne_zero S))
  exact hard.pr_le small fun x possible ⟨y, solves, begins⟩ =>
    ⟨g x y, sound x possible y solves, answers x y ((short n x possible).trans long) begins⟩

end NashFromLpn
