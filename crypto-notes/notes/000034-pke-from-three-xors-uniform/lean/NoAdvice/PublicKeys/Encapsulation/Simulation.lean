import NoAdvice.Method.FastTime
import NoAdvice.Method.Private
import NoAdvice.PublicKeys.Notions
import NoAdvice.PublicKeys.Reduction
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.PublicKeys.KeyEncapsulation.SecurityOfChain

/-! # Key encapsulation: simulating the programs

The public key is a chain of encoded programs. The sender reads each of them along one path, and ends with a capsule and
a session key. The adversary's *view* consists of the public key, the capsule, the session key, and the last secret key
punctured at the capsule.

This file and the next two prove Proposition 20.5(a): in that view, the capsule and the session key look uniform. The
first step replaces every encoding by its simulation along the sender's path. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
open scoped NoAdvice.ContextFirst
namespace NoAdvice.Encapsulation
open Fast Pke Pke.Path Pke.Path.Parts Unif
reuse Pke.Path in ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain :
  Generators.Computed.prf Generators.Computed.linkRoot Generators.Computed.pay Parts.Computed.headSim
reuse Pke.Path.Parts in ThreeXors.PublicKeys.KeyEncapsulation.SimulationOfChain :
  trueView view_whole walk_close_trueView

/-- The secret keys, one for each name in the chain. -/
abbrev KeyChain (n ρ : ℕ) : Type := Fin (ρ + 2) → V n

/-- The hidden branch of the first program: a key, a hash matrix and a masked string. -/
abbrev Branch (n ρ s : ℕ) (Ks : Type) : Type := V n × Hash n ρ s × Path.Hidden n ρ s Ks

/-- The sender's coins, a spare capsule and the secret keys. -/
abbrev Secrets (n ρ s : ℕ) : Type := V (ρ + 1) × Blocks (ρ + 1) s × KeyChain n ρ

/-! ## The views at one parameter -/
section One
variable {n ρ s : ℕ} {Ks R₀ E₀ R₁ E₁ : Type} [AddCommGroup Ks] (S : Parts n ρ s Ks R₀ E₀ R₁ E₁)

/-- The secret keys, with the capsule and the last tag to which they lead the sender. -/
def truth (ξ : Secrets n ρ s) : Payload n ρ s Ks :=
  let y := complete (fun i => S.prf (ξ.2.2 i)) 0 (start s ξ.1) ξ.2.1
  (ξ.2.2, y, (S.prf (ξ.2.2 (Fin.last _)) y).1)

/-- The simulation of the first program along x. Its output leads the sender to the capsule and the last tag in w. -/
def simulatedHead (w : Payload n ρ s Ks) (x : V (ρ + 1)) (ω : Branch n ρ s Ks) (r : R₀) : E₀ :=
  S.headSim (flat (start s x)) (S.tree.leaving (w.1 0) (flat (start s x))) (S.pay w (start s x)) ω r

/-- The view in which the first program is given by E, and the others are encoded with the coins r. -/
def withHead (w : Payload n ρ s Ks) (r : Fin (ρ + 1) → R₁) (E : E₀) : View n ρ s Ks E₀ E₁ :=
  ((E, fun i => S.linkBox.enc (S.linkRoot (w.1 i.castSucc) (w.1 i.succ)) (r i)),
    w.2.1, S.tree.leaving (w.1 (Fin.last _)) (flat w.2.1), w.2.2.2)

/-- Some seed makes the first program take its hidden branch. -/
def Triggers (ω : Branch n ρ s Ks) : Prop := ∃ seed, (ω.2.2 + S.long seed).1 = 0

/-- Otherwise the first program outputs the true tag. -/
theorem head_value_truth [Bits Ks] [LinearBits Ks] (ξ : Secrets n ρ s) {ω : Branch n ρ s Ks} (free : ¬Triggers S ω) :
    S.head.value (0, ξ.2.2 0, ω) (flat (start s ξ.1)) = S.pay (truth S ξ) (start s ξ.1) := by
  rw [S.head_value, ite_eq_right (not_exists.1 free _)]
  exact (explain_post (φ := fun i => S.prf (ξ.2.2 i)) (y := complete (fun i => S.prf (ξ.2.2 i)) 0 (start s ξ.1) ξ.2.1)
    fun _ => complete_of_le (Nat.zero_le _)).symm

variable [Finite Ks] [Finite R₀] [Nonempty R₀] [Finite R₁] [Nonempty R₁]

/-- The view of an honest encapsulation. -/
def realView : Law (View n ρ s Ks E₀ E₁) := law fun p : (KeyChain n ρ × Rest n ρ s Ks R₀ R₁) × V (ρ + 1) =>
  S.challenge p.1.1 p.1.2 (S.walk (S.key p.1.1 p.1.2) p.2).1 (S.walk (S.key p.1.1 p.1.2) p.2).2.2

/-- All the programs are simulated, and the first j blocks of the capsule are uniform. -/
def hybridView (j : ℕ) : Law (View n ρ s Ks E₀ E₁) := law fun p : Advice n ρ s Ks R₀ R₁ × KeyChain n ρ =>
  S.hybrid j p.1.1 p.1.2.1 p.1.2.2 fun i => whole (p.2 i)

/-- In the first hybrid, the programs are simulated along the true names. -/
theorem hybridView_zero : hybridView S 0 =
    law fun p : (Secrets n ρ s × Branch n ρ s Ks) × R₀ × (Fin (ρ + 1) → R₁) =>
      S.view p.1.1.1 (p.1.2, p.2) (fun i => whole (p.1.1.2.2 i)) (truth S p.1.1).2.1 (truth S p.1.1).2.2 := by
  let regroup : (Secrets n ρ s × Branch n ρ s Ks) × R₀ × (Fin (ρ + 1) → R₁) ≃ Advice n ρ s Ks R₀ R₁ × KeyChain n ρ :=
    ⟨fun (((x, y, k), ω), r) => ((x, (ω, r), y), k), fun ((x, (ω, r), y), k) => (((x, y, k), ω), r),
      fun _ => rfl, fun _ => rfl⟩
  simp only [hybridView, Parts.hybrid, cutPrf_whole]
  exact (law_equiv regroup _).symm

/-- For nearly all keys, the sender finds the true capsule and session key. -/
theorem realView_close [Bits Ks] [LinearBits Ks] (correct : S.Correct 0) : Close (1 / 2 ^ n) (realView S)
    (law fun p : (Secrets n ρ s × Branch n ρ s Ks) × R₀ × (Fin (ρ + 1) → R₁) =>
      trueView S p.1.1.1 (p.1.2, p.2) p.1.1.2.1 p.1.1.2.2) := by
  let regroup : (V (ρ + 1) × Blocks (ρ + 1) s) × KeyChain n ρ × Rest n ρ s Ks R₀ R₁ ≃
      (Secrets n ρ s × Branch n ρ s Ks) × R₀ × (Fin (ρ + 1) → R₁) :=
    ⟨fun ((x, y), k, ω, r) => (((x, y, k), ω), r), fun (((x, y, k), ω), r) => ((x, y), k, ω, r),
      fun _ => rfl, fun _ => rfl⟩
  rw [← law_equiv regroup, law_prod, realView,
    ← law_comp_snd fun _ => law_fst (Ξ := Blocks (ρ + 1) s) fun x : V (ρ + 1) => x, law_prod']
  exact (Close.bind (unif (V (ρ + 1) × Blocks (ρ + 1) s)) fun ξ => walk_close_trueView correct ξ.1 ξ.2).mono (by simp)

end One

/-! ## The reduction -/

/-- Algorithms cannot tell an encoding of the program P from its simulation along a path. -/
def Simulates {α : Type} [HasInput α] (e : α → Unif.Tree) {St Out R E : α → Type} {d : α → ℕ} [∀ a, Coded (St a)]
    [∀ a, Coded (E a)] [∀ a, Finite (R a)] [∀ a, Nonempty (R a)] (B : ∀ a, Simulated (St a) (Out a) (R a) (E a) (d a))
    (P : ∀ a, Program (St a) (Out a)) : Prop :=
  Secure (ext e fun a => St a × V (d a)) (fun p => law ((B p.1).enc p.2.1))
    fun p => law ((B p.1).sim p.2.2 ((P p.1).leaving p.2.1 p.2.2) ((P p.1).value p.2.1 p.2.2))

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {n ρ s : α → ℕ} {Ks R₀ E₀ R₁ E₁ : α → Type}
  [∀ a, Bits (Ks a)] [∀ a, Coded (Ks a)] [∀ a, Coded (Idx (Ks a))]
  [∀ a, AddCommGroup (Ks a)] [∀ a, LinearBits (Ks a)] [∀ a, Finite (Ks a)]
  [∀ a, Coded (R₀ a)] [∀ a, Finite (R₀ a)] [∀ a, Nonempty (R₀ a)] [∀ a, Coded (E₀ a)]
  [∀ a, Coded (R₁ a)] [∀ a, Finite (R₁ a)] [∀ a, Nonempty (R₁ a)] [∀ a, Coded (E₁ a)]
  {S : ∀ a, Parts (n a) (ρ a) (s a) (Ks a) (R₀ a) (E₀ a) (R₁ a) (E₁ a)}

variable (e S) in
/-- The parts of the key encapsulation are computed, correct, and secure against algorithms. -/
structure SecureParts : Prop where
  computed : Parts.Computed e S
  coins : Coins e R₀ ∧ Coins e R₁
  correct : ∀ a, (S a).Correct 0
  lengths : ∀ a, 3 * n a ≤ ρ a ∧ n a < s a
  seed : Negligible e fun a => 1 / 2 ^ n a
  double : LooksUniform e fun a => (S a).double
  leaf : LooksUniform e fun a => (S a).leaf
  long : LooksUniform e fun a => (S a).long
  head : Simulates e (fun a => (S a).headBox) fun a => (S a).head
  link : Simulates e (fun a => (S a).linkBox) fun a => (S a).link

/-- Tells `ptime` that the lengths are computed, and that coins and session keys can be drawn. -/
scoped macro "lengths_of " h:term : tactic => `(tactic| (
  have := ($h).computed.seed
  have := ($h).computed.rounds
  have := ($h).computed.width
  have := ($h).coins.1
  have := ($h).coins.2
  have := ($h).computed.session.pAdd
  have := ($h).computed.session.bounded
  have := coins_of_space ($h).computed.session))

namespace SecureParts
variable (h : SecureParts e S)
include h

theorem ptime_leaving :
    PTime (ext e fun a => V (n a) × V ((ρ a + 1) * s a)) fun p => (S p.1).tree.leaving p.2.1 p.2.2 := by
  lengths_of h
  exact h.computed.tree.leaving (d := fun a => (ρ a + 1) * s a) (by ptime) (by ptime)

theorem ptime_truth : PTime (ext e fun a => Secrets (n a) (ρ a) (s a)) fun p => truth (S p.1) p.2 := by
  lengths_of h
  have := Generators.Computed.prf h.computed.toComputed
  unfold truth
  ptime

theorem ptime_simulatedHead :
    PTime (ext e fun a => Payload (n a) (ρ a) (s a) (Ks a) × V (ρ a + 1) × Branch (n a) (ρ a) (s a) (Ks a) × R₀ a)
      fun p => simulatedHead (S p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  lengths_of h
  have := h.ptime_leaving
  have := Generators.Computed.pay h.computed.toComputed
  have := Parts.Computed.headSim h.computed
  unfold simulatedHead
  ptime

theorem ptime_withHead : PTime (ext e fun a => Payload (n a) (ρ a) (s a) (Ks a) × (Fin (ρ a + 1) → R₁ a) × E₀ a)
    fun p => withHead (S p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  lengths_of h
  have := h.ptime_leaving
  have := h.computed.linkBox.enc
  have := Generators.Computed.linkRoot h.computed.toComputed
  unfold withHead
  ptime

/-- All the programs but the first are replaced by their simulations, along any names. -/
theorem links :
    Secure (ext e fun a => V (ρ a + 1) × Branch (n a) (ρ a) (s a) (Ks a) × R₀ a × Payload (n a) (ρ a) (s a) (Ks a))
      (fun ⟨a, x, ω, r, k, y, t⟩ => law fun r' => (S a).honest x (ω, r, r') k y t)
      (fun ⟨a, x, ω, r, k, y, t⟩ => law fun r' => (S a).view x (ω, r, r') (fun i => whole (k i)) y t)
      (β := fun p => View (n p.1) (ρ p.1) (s p.1) (Ks p.1) (E₀ p.1) (E₁ p.1)) := by
  lengths_of h
  have all : Secure (ext e fun a => Fin (ρ a + 1) → LinkState (n a) × V (ρ a * s a))
      (fun p => law fun (r : Fin (ρ p.1 + 1) → R₁ p.1) i => (S p.1).linkBox.enc (p.2 i).1 (r i))
      fun p => law fun (r : Fin (ρ p.1 + 1) → R₁ p.1) i => (S p.1).linkBox.sim (p.2 i).2
        ((S p.1).link.leaving (p.2 i).1 (p.2 i).2) ((S p.1).link.value (p.2 i).1 (p.2 i).2) (r i) := by
    have := h.computed.linkBox.enc
    have := h.computed.linkBox.sim
    have := h.computed.toComputed.link.leaving (d := fun a => ρ a * s a) (by ptime) (by ptime)
    have := h.computed.toComputed.link.value (d := fun a => ρ a * s a) (by ptime) (by ptime)
    exact Secure.pi (fun p i => (S p.1).linkBox.enc (p.2 i).1) (fun p i => (S p.1).linkBox.sim (p.2 i).2 _ _)
      (Secure.pull h.link fun q => ⟨q.1.1, q.1.2 q.2⟩)
  have := h.ptime_leaving
  have := h.ptime_simulatedHead
  have := Generators.Computed.linkRoot h.computed.toComputed
  exact all.through
    (fun p => ⟨p.1, fun i => ((S p.1).linkRoot (p.2.2.2.2.1 i.castSucc) (p.2.2.2.2.1 i.succ),
      flat (Fin.tail (name (start _ p.2.1) p.2.2.2.2.2.1 i.castSucc)))⟩)
    (fun p E => let w := p.2.2.2.2; ((simulatedHead (S p.1) w p.2.1 p.2.2.1 p.2.2.2.1, E),
      w.2.1, (S p.1).tree.leaving (w.1 (Fin.last _)) (flat w.2.1), w.2.2.2))
    (fun _ => rfl) fun _ => law_congr fun _ => view_whole ..

/-- If the hidden branch is never taken, the first program is replaced by its simulation. -/
theorem first_program :
    Secure (sub (ext e fun a => Secrets (n a) (ρ a) (s a) × Branch (n a) (ρ a) (s a) (Ks a))
        fun p => ¬Triggers (S p.1) p.2.2)
      (fun p => law fun r => trueView (S p.1.1) p.1.2.1.1 (p.1.2.2, r) p.1.2.1.2.1 p.1.2.1.2.2)
      fun p => law fun r => (S p.1.1).honest p.1.2.1.1 (p.1.2.2, r) p.1.2.1.2.2
        (truth (S p.1.1) p.1.2.1).2.1 (truth (S p.1.1) p.1.2.1).2.2 := by
  lengths_of h
  have := h.ptime_truth
  have := h.ptime_withHead
  refine Secure.reduction h.head (fun p => Fin (ρ p.1.1 + 1) → R₁ p.1.1)
    (fun p _ => ⟨p.1.1, (0, p.1.2.1.2.2 0, p.1.2.2), flat (start _ p.1.2.1.1)⟩)
    (fun p => withHead (S p.1.1) (truth (S p.1.1) p.1.2.1)) (fun _ => law_prod' _) fun ⟨⟨a, ξ, ω⟩, free⟩ => ?_
  dsimp only
  rw [head_value_truth (S a) ξ free, (S a).head_leaving]
  exact law_prod' _

/-- **The real view looks like the first hybrid,** in which every program is simulated. -/
theorem real_hybrid : Secure e (fun a => realView (S a)) fun a => hybridView (S a) 0 := by
  lengths_of h
  have := h.ptime_truth
  simp only [hybridView_zero]
  refine (Secure.of_close (fun a => realView_close (S a) (h.correct a)) h.seed).trans ?_
  refine Secure.law_unless (fun p => ¬Triggers (S p.1) p.2.2) (h.seed.mono fun a => ?_) (h.first_program.trans ?_)
    (Ξ := fun a => Secrets (n a) (ρ a) (s a) × Branch (n a) (ρ a) (s a) (Ks a))
  · simp only [not_not]
    exact IsPart.pr_le (get := (·.2.2.2)) (set := fun p v => (p.1, p.2.1, p.2.2.1, v)) {} fun _ => (S a).pr_flag_eq_zero
  · exact h.links.reduction (fun p => R₀ p.1.1) (fun p r => ⟨p.1.1, p.1.2.1.1, p.1.2.2, r, truth (S p.1.1) p.1.2.1⟩)
      (fun _ _ v => v) (fun _ => law_prod _) fun _ => law_prod _

end SecureParts
end NoAdvice.Encapsulation
