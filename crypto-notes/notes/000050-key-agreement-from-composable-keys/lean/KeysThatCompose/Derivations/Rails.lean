import KeysThatCompose.Derivations.Rounds
import KeysThatCompose.Derivations.Sharing

/-!
# Every round is a gadget (Lemma 8.1)

Bob's request holds the old line with shares `c`, which he knows and Alice does not. The share that he should receive
from a gate depends on its control and its summary at `c`. So Alice answers once for every guess at these two values.
Each such answer is a *rail*, and only the rails that guess the control rightly get through: the others are dummies.

What should she put on the rails? Let `z` be a sharing of 0. The *profile* of `z` gives each rail the value that its
gate would have at `c + z` if the guess were right. Alice shares her bit in the scheme that the profiles span.

* If the request is real, then every `c + z` is a sharing of 1. The gates take it to a sharing of 1 for the new line, so
  by linearity Bob receives a sharing of her bit.
* If the request is a dummy, then `c` itself is one of the `z`. Its profile vanishes on every rail that gets through, so
  adding it changes her bit and nothing that can be seen.

The paper chooses the bits on the rails separately for each rule. This one choice serves for all of them.
-/

noncomputable section
namespace KeysThatCompose.Derivations
open Complexity

/-- A gate, with guesses at its control and at its summary. -/
abbrev Rail (W M : Type) : Type := W × F2 × M

namespace Round
variable {V W M G X Slot : Type} [Fintype V] [Finite W] [Finite M] [Finite Slot] [AddCommGroup M] [Module F2 M]
  [Group G] [MulAction G X] (ρ : Round V W M G X Slot)

/-! ## What the parties do -/

def profile (z : V → F2) (r : Rail W M) : F2 := (r.2.1 + ρ.control r.1 z) * ρ.test r.1 (r.2.2 + ρ.summary r.1 z)

/-- The scheme in which Alice shares her bit among the rails. -/
def railScheme (A : Scheme V) : Scheme (Rail W M) := .span F2 ((fun z => (1, ρ.profile z)) '' {z | (0, z) ∈ A})

/-- Alice's coins. She shares her bit among the rails, and the bit of each rail among its slots. -/
def choices (A : Scheme V) (a : F2) : Law (Rail W M → Shuffle Slot G) :=
  (share (ρ.railScheme A) a).bind fun secret => Law.pi fun r =>
    shuffles (anyOf (ρ.inference r.1).slots) (fun _ => (ρ.inference r.1).mask) (secret r)

/-- The pairs on one rail. Alice exchanges Bob's points so that the premises have value 1 just if the guess is right. -/
def pairs (request : Holding V X) (r : Rail W M) : Holding Slot X :=
  (ρ.inference r.1).pair (fun j => request (ρ.left r.1) ((1 + (ρ.inference r.1).either) * (1 + r.2.1) + j))
    fun j => request (ρ.right r.1) (1 + r.2.1 + j)

/-- Alice commits on every rail. -/
def reply (coins : Rail W M → Shuffle Slot G) (request : Holding V X) (r : Rail W M) : Holding Slot X :=
  shuffle (coins r) (ρ.pairs request r)

/-- The rail of the gate `w` on which both guesses are right. -/
def rightRail (c : V → F2) (w : W) : Rail W M := (w, ρ.control w c, ρ.summary w c)

/-- Bob's mask on the point that comes first in the second premise of that rail. -/
def ownMask (k : Shuffle V G) (w : W) : G := k.2 (ρ.right w) (1 + ρ.control w k.1)

/-- What Bob, whose coins were `k`, takes from the gate `w` for its conclusion `τ`. -/
def conclusion (k : Shuffle V G) (reply : Rail W M → Holding Slot X) (w : W) (τ : Slot) (j : F2) : X :=
  (ρ.inference w).undo (ρ.ownMask k w) •
    reply (ρ.rightRail k.1 w) ((ρ.inference w).slot (ρ.ownMask k w) τ) ((ρ.inference w).either * k.1 (ρ.left w) + j)

/-- The points with which Bob holds the new line `B`. -/
def receive (x : X) (B : Line V G) (k : Shuffle V G) (reply : Rail W M → Holding Slot X) : Holding V X :=
  fun o j => (ρ.source o).elim (B.sides x o j) fun p => ρ.conclusion k reply p.1 p.2 j

variable {ρ} {x : X} {A B : Line V G} {k : Shuffle V G} {c : V → F2}

omit [Fintype V] in
/-- Bob's request holds each literal with his share, and with the opposite value once its points are exchanged. -/
theorem heldBy_request (masks : ∀ i j, k.2 i j ∈ (A.masks i).support) (i : V) {flip v : F2} (eq : k.1 i + flip = v) :
    (A.label i).HeldBy x (fun j => shuffle k (A.sides x) i (flip + j)) v :=
  fun j => ⟨_, masks i (flip + j), by rw [← eq, add_assoc]; rfl⟩

/-! ## A dummy request -/

/-- A rail whose guess at the control is wrong hides its bit. -/
theorem Valid.wrong_rail (h : ρ.Valid x A B) {s : F2} (mem : (s, k.1) ∈ A.scheme)
    (masks : ∀ i j, k.2 i j ∈ (A.masks i).support) {r : Rail W M} (wrong : r.2.1 ≠ ρ.control r.1 k.1) (b : F2) :
    shuffled (anyOf (ρ.inference r.1).slots) (fun _ => (ρ.inference r.1).mask) b (ρ.pairs (shuffle k (A.sides x)) r) =
      shuffled (anyOf (ρ.inference r.1).slots) (fun _ => (ρ.inference r.1).mask) 0
        (ρ.pairs (shuffle k (A.sides x)) r) := by
  classical
  obtain ⟨R, valid, -⟩ := h.infers r.1
  have values : ∀ either u v guess : F2, (either = 0 → u = v) → guess ≠ either * u + v →
      (either = 0 → v + (1 + guess) = 0) ∧ u + (1 + either) * (1 + guess) = v + (1 + guess) := by decide
  obtain ⟨zero, same⟩ := values _ _ _ _ (fun both => h.agree r.1 both _ _ mem) wrong
  obtain ⟨τ, hτ, alike⟩ := valid.dummy _ zero _ _ (heldBy_request masks _ same) (heldBy_request masks _ rfl)
  refine shuffled_eq_of_hiding (fun _ => valid.mask) (single_mem_anyOf hτ 1) (fun σ hσ => ?_) b
  obtain rfl : σ = τ := by simpa [Pi.single_apply] using hσ
  exact alike

/-- **Hide.** The reply to a dummy does not depend on Alice's bit. -/
theorem Valid.hide (h : ρ.Valid x A B) (hk : k ∈ (shuffles A.scheme A.masks 0).support) (a : F2) :
    (ρ.choices A.scheme a).map (ρ.reply · (shuffle k (A.sides x))) =
      (ρ.choices A.scheme 0).map (ρ.reply · (shuffle k (A.sides x))) := by
  obtain ⟨dummy, masks⟩ := (mem_support_shuffles ⟨0, A.scheme.zero_mem⟩).1 hk
  have railByRail (a : F2) (q : Holding V X) : (ρ.choices A.scheme a).map (ρ.reply · q) =
      (share (ρ.railScheme A.scheme) a).bind fun secret => Law.pi fun r =>
        shuffled (anyOf (ρ.inference r.1).slots) (fun _ => (ρ.inference r.1).mask) (secret r) (ρ.pairs q r) := by
    simp only [shuffled, Law.pi_map]
    rfl
  rcases F2.eq_zero_or_one a with rfl | rfl
  · rfl
  have own : (1, ρ.profile k.1) ∈ ρ.railScheme A.scheme := Submodule.subset_span ⟨k.1, dummy, rfl⟩
  rw [railByRail, railByRail, share_eq_map own, Law.map_bind]
  refine Law.bind_congr _ fun secret => congrArg Law.pi (funext fun r => ?_)
  by_cases guess : r.2.1 = ρ.control r.1 k.1
  · simp [profile, guess, F2.module_add_self]
  · rw [h.wrong_rail dummy masks guess, h.wrong_rail dummy masks guess (secret r)]

/-! ## A real request -/

omit [Finite W] [Finite M] [Finite Slot] in
/-- The value of each gate can be divided among its slots. -/
theorem Valid.exists_division (h : ρ.Valid x A B) (value : W → F2) :
    ∃ t : W → Slot → F2, ∀ w, ∑ τ ∈ (ρ.inference w).slots, t w τ = value w := by
  classical
  choose τ hτ using fun w => (h.infers w).choose_spec.1.nonempty
  exact ⟨_, fun w => single_mem_anyOf (hτ w) (value w)⟩

omit [Finite W] [Finite M] [Finite Slot] in
/-- The bits on the right rails, however they are divided among the slots, share Alice's bit for the new line. -/
theorem Valid.right_rails (h : ρ.Valid x A B) (real : (1, c) ∈ A.scheme) {p : F2 × (Rail W M → F2)}
    (hp : p ∈ ρ.railScheme A.scheme) (t : W → Slot → F2)
    (ht : ∀ w, ∑ τ ∈ (ρ.inference w).slots, t w τ = p.2 (ρ.rightRail c w)) :
    ∃ c', (p.1, c') ∈ B.scheme ∧ ∀ o, (B.label o).Trivial ∨ c' o = (ρ.source o).elim 0 fun p => t p.1 p.2 := by
  let Shares (s : F2) (value : W → F2) : Prop :=
    ∀ t : W → Slot → F2, (∀ w, ∑ τ ∈ (ρ.inference w).slots, t w τ = value w) →
      ∃ c', (s, c') ∈ B.scheme ∧ ∀ o, (B.label o).Trivial ∨ c' o = (ρ.source o).elim 0 fun p => t p.1 p.2
  have add {s s' v v'} (first : Shares s v) (second : Shares s' v') : Shares (s + s') (v + v') := fun t ht => by
    obtain ⟨t₁, ht₁⟩ := h.exists_division v
    obtain ⟨c₁, mem₁, eq₁⟩ := first t₁ ht₁
    obtain ⟨c₂, mem₂, eq₂⟩ := second (t - t₁) fun w => by simp [ht, ht₁]
    refine ⟨c₁ + c₂, B.scheme.add_mem mem₁ mem₂, fun o => or_iff_not_imp_left.2 fun ho => ?_⟩
    rw [Pi.add_apply, (eq₁ o).resolve_left ho, (eq₂ o).resolve_left ho]
    cases ρ.source o <;> simp
  have zero : Shares 0 0 := fun t ht =>
    add (h.sound c real) (h.sound c real) t fun w => (ht w).trans (F2.module_add_self _).symm
  suffices Shares p.1 fun w => p.2 (ρ.rightRail c w) from this t ht
  clear ht
  induction hp using Submodule.span_induction with
  | mem _ generator =>
    obtain ⟨z, hz, rfl⟩ := generator
    refine fun t ht => h.sound (c + z) (A.scheme.add_mem real hz) t fun w => (ht w).trans ?_
    simp only [profile, rightRail, value, control_add, summary_add]
  | zero => exact zero
  | add _ _ _ _ first second => exact add first second
  | smul b _ _ ih =>
    rcases F2.eq_zero_or_one b with rfl | rfl
    · rwa [zero_smul]
    · rwa [one_smul]

/-- **Hold.** After a real request, Bob holds the new line, and its value is Alice's bit. -/
theorem Valid.hold (h : ρ.Valid x A B) (isMask : ∀ o, IsMask (B.masks o)) (nonempty : ∃ c, (1, c) ∈ A.scheme)
    (hk : k ∈ (shuffles A.scheme A.masks 1).support) {a : F2} {coins : Rail W M → Shuffle Slot G}
    (hcoins : coins ∈ (ρ.choices A.scheme a).support) :
    B.HeldBy x (ρ.receive x B k (ρ.reply coins (shuffle k (A.sides x)))) a := by
  obtain ⟨real, masks⟩ := (mem_support_shuffles nonempty).1 hk
  obtain ⟨secret, hsecret, hcoins⟩ := Law.mem_support_bind.1 hcoins
  have origin : (1, ρ.profile 0) ∈ ρ.railScheme A.scheme := Submodule.subset_span ⟨0, A.scheme.zero_mem, rfl⟩
  replace hsecret := (mem_support_share ⟨a • ρ.profile 0, by simpa using Submodule.smul_mem _ a origin⟩).1 hsecret
  have onRail (r : Rail W M) := (mem_support_shuffles
    (let ⟨t, ht⟩ := h.exists_division fun _ => secret r; ⟨t r.1, ht r.1⟩)).1 (Law.mem_support_pi.1 hcoins r)
  choose R valid source using h.infers
  obtain ⟨c', mem, eq⟩ := h.right_rails real hsecret
    (fun w τ => (coins (ρ.rightRail k.1 w)).1 ((ρ.inference w).slot (ρ.ownMask k w) τ)) fun w =>
      have permutes := (valid w).permutes (ρ.ownMask k w) (masks ..)
      (Finset.sum_nbij _ (fun _ => @permutes.1 _) permutes.2.1 permutes.2.2 fun _ _ => rfl).trans
        (onRail (ρ.rightRail k.1 w)).1
  refine ⟨c', mem, fun o => ?_⟩
  suffices held : (B.label o).HeldBy x _ ((ρ.source o).elim 0 fun p =>
      (coins (ρ.rightRail k.1 p.1)).1 ((ρ.inference p.1).slot (ρ.ownMask k p.1) p.2)) from
    (eq o).elim (fun trivial => trivial.heldBy held _) fun eq => eq ▸ held
  intro j
  unfold receive
  rcases ho : ρ.source o with _ | ⟨w, τ⟩
  · rw [Option.elim_none, Option.elim_none, zero_add]
    exact (isMask o).masked_self _
  obtain ⟨hτ, label⟩ := source w o τ ho
  have values : ∀ either u v : F2, (either = 0 → u = v) → let right := v + (1 + (either * u + v))
      (either = 0 → right = 1) ∧ u + (1 + either) * (1 + (either * u + v)) = right + either ∧
        ∀ b j, right + 1 + (b + (either * u + j)) = b + j := by decide
  obtain ⟨one, left, type⟩ := values _ _ _ fun both => h.agree w both _ _ real
  rw [label, Option.elim_some, Option.elim_some, ← type]
  exact (valid w).real _ one _ _ (heldBy_request masks _ left) (heldBy_request masks _ rfl) (ρ.ownMask k w) (masks ..)
    (by rw [add_zero]; rfl) τ hτ _ ((onRail (ρ.rightRail k.1 w)).2 ..) _

end Round
end KeysThatCompose.Derivations
