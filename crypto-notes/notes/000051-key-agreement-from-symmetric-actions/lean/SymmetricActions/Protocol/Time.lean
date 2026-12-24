import SymmetricActions.Protocol.Program
import SymmetricActions.Protocol.Exchange
import Shared.Complexity.PolyTime

/-! # Gadgets take polynomial time -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity
set_option synthInstance.maxSize 2000

section
variable {α : Type} {e : α → Tree} {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]

@[ptime] theorem ptime_total {q : ∀ a, List (ι a)} {c : ∀ a, ι a → F2} (hq : PTime e q)
    (hc : PTime (ext e ι) fun p => c p.1 p.2) : PTime e fun a => total (q a) (c a) := by
  unfold total; polytime

variable [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] {E : ∀ a, List (List (ι a))}

@[ptime] theorem ptime_project {r : ∀ a, ι a → F2} (hι : Listed e ι) (hE : PTime e E) (hr : PTime e r) :
    PTime e fun a => project (E a) (r a) := by
  unfold project; polytime

@[ptime] theorem ptime_particular {q : ∀ a, List (ι a)} (hι : Listed e ι) (hE : PTime e E) (hq : PTime e q) :
    PTime e fun a => particular (E a) (q a) := by
  unfold particular; polytime

/-- A solvable linear system is solved in polynomial time, even if it is given only as a procedure. -/
theorem exists_ptime_preimage [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] (hι : Listed e ι)
    {f : ∀ a, (ι a → F2) → κ a → F2} {b : ∀ a, κ a → F2} (hf : PTime e fun a k i => f a (Pi.single i 1) k)
    (hb : PTime e b) (add : ∀ a c c' k, f a (c + c') k = f a c k + f a c' k) (solvable : ∀ a, ∃ c, f a c = b a) :
    ∃ c : ∀ a, ι a → F2, PTime e c ∧ ∀ a, f a (c a) = b a := by
  have same (a c) : (Matrix.of fun k i => f a (Pi.single i 1) k).mulVec c = f a c :=
    funext fun k => (additive_eq_sum (f := (f a · k)) (add a · · k) c).symm
  obtain ⟨c, hc, h⟩ := PTime.exists_mulVec_eq (A := fun a => .of fun k i => f a (Pi.single i 1) k) (by polytime) hι hf hb
  simp only [same] at h
  exact ⟨c, hc, fun a => h a (solvable a)⟩

end

section
variable {n m : ℕ} {I : Type} [Finite I] [Coded I]

instance : Coded (Line n I) :=
  .comap (fun L : Line n I => (L.claim, L.secret, L.equations)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl
instance : Coded (Wire n I) :=
  .comap (fun w : Wire n I => (w.kind, w.factor, w.flip, w.slot)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl
instance : Coded (Gadget n I) :=
  .comap (fun G : Gadget n I => (G.source, G.target, G.wire)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl
instance : Coded (Program n I m) :=
  .comap (fun P : Program n I m => (P.gadget, P.result)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

end

variable {α : Type} {e : α → Tree} {n : α → ℕ} {I X : α → Type} [∀ a, Coded (X a)] {x : ∀ a, X a} {s : α → F2}
  {ρ : ∀ a, Claim (n a)} {card : ∀ a, Card (n a) (X a)}

/-! ## Cards -/

@[ptime] theorem ptime_endpoint {l : ∀ a, Color (n a)} (hl : PTime e l) (hs : PTime e s) :
    PTime e fun a => endpoint (l a) (s a) := by
  unfold endpoint; polytime

@[ptime] theorem ptime_side (hn : PTime e n) (hρ : PTime e ρ) (hs : PTime e s) : PTime e fun a => side (ρ a) (s a) := by
  unfold side; polytime

@[ptime] theorem ptime_face (hn : PTime e n) (hx : PTime e x) (hρ : PTime e ρ) (hs : PTime e s) :
    PTime e fun a => face (x a) (ρ a) (s a) := by
  unfold face; polytime

@[ptime] theorem ptime_trim {o : ∀ a, Option (Color (n a))} (hn : PTime e n) (hρ : PTime e ρ) (ho : PTime e o)
    (hc : PTime e card) : PTime e fun a => trim (ρ a) (o a) (card a) := by
  unfold trim; polytime

/-- Objects are relabeled in polynomial time. -/
def Relabels (e : α → Tree) (n : α → ℕ) (X : α → Type) [∀ a, Coded (X a)] [∀ a, MulAction (Perm (Fin (n a))) (X a)] : Prop :=
  PTime (ext e fun a => Perm (Fin (n a)) × X a) fun p => p.2.1 • p.2.2

variable [∀ a, MulAction (Perm (Fin (n a))) (X a)]

theorem Relabels.pull {α' : Type} {e' : α' → Tree} (h : Relabels e n X) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Relabels e' (fun a => n (φ a)) fun a => X (φ a) :=
  PTime.pull h (fun p : Σ a, Perm (Fin (n (φ a))) × X (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map fun a => Perm (Fin (n a)) × X a)

@[ptime] theorem ptime_shuffle {g : ∀ a, Perm (Fin (n a))} (hn : PTime e n) (hX : Relabels e n X)
    (hg : PTime e g) (hc : PTime e card) : PTime e fun a => shuffle (g a) (card a) := by
  simp only [shuffle_def]
  refine .pair (PTime.subst (f := fun a (p : Perm (Fin (n a)) × X a) => p.1 • p.2) hX (hg.pair hc.fst)) ?_
  polytime

/-! ## Lines -/

variable [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] [∀ a, Coded (I a)] {L : ∀ a, Line (n a) (I a)}
  {G : ∀ a, Gadget (n a) (I a)} {deck : ∀ a, Deck (n a) (I a) (X a)} {β : ∀ a, RequestCoins (n a) (I a)}
  {pairs : ∀ a, Pairs (n a) (I a) (X a)} {r : ∀ a, Leaf (n a) (I a) → F2}
variable (hn : PTime e n) (hI : Listed e I)
include hn hI

@[ptime] theorem ptime_system (hL : PTime e L) : PTime e fun a => (L a).system := by
  unfold Line.system; polytime

@[ptime] theorem ptime_blind (hL : PTime e L) (hr : PTime e r) : PTime e fun a => (L a).blind (r a) := by
  unfold Line.blind; polytime

@[ptime] theorem ptime_sharing (hL : PTime e L) (hs : PTime e s) : PTime e fun a => (L a).sharing (s a) := by
  change PTime e fun a k => s a * particular (L a).system (L a).secret k
  polytime

@[ptime] theorem ptime_deal (hL : PTime e L) (hx : PTime e x) (hr : PTime e r) : PTime e fun a => (L a).deal (x a) (r a) := by
  unfold Line.deal; polytime

@[ptime] theorem ptime_refresh {π : ∀ a, Leaf (n a) (I a) × F2 → Perm (Fin (n a))} (hX : Relabels e n X)
    (hL : PTime e L) (hd : PTime e deck) (hr : PTime e r) (hπ : PTime e π) :
    PTime e fun a => (L a).refresh (deck a) (r a) (π a) := by
  unfold Line.refresh; polytime

/-! ## Gadgets -/

@[ptime] theorem ptime_lay (hG : PTime e G) (hx : PTime e x) (hd : PTime e deck) : PTime e fun a => (G a).lay (x a) (deck a) := by
  unfold Gadget.lay recolor; polytime

@[ptime] theorem ptime_relay (hX : Relabels e n X) (hG : PTime e G) (hx : PTime e x) (hd : PTime e deck)
    (hβ : PTime e β) : PTime e fun a => (G a).relay (x a) (deck a) (β a) := by
  unfold Gadget.relay; polytime

@[ptime] theorem ptime_request (hX : Relabels e n X) (hG : PTime e G) (hx : PTime e x) (hs : PTime e s)
    (hβ : PTime e β) : PTime e fun a => (G a).request (x a) (s a) (β a) := by
  unfold Gadget.request; polytime

@[ptime] theorem ptime_bits {seeds : ∀ a, Seeds (n a) (I a)} {k : ∀ a, Commitment (n a) (I a)} (hG : PTime e G) (hs : PTime e s)
    (hseeds : PTime e seeds) (hk : PTime e k) : PTime e fun a => (G a).bits (s a) (seeds a) (k a) := by
  unfold Gadget.bits; polytime

@[ptime] theorem ptime_reply {coins : ∀ a, ReplyCoins (n a) (I a)} (hX : Relabels e n X) (hG : PTime e G)
    (hs : PTime e s) (hp : PTime e pairs) (hc : PTime e coins) : PTime e fun a => (G a).reply (s a) (pairs a) (coins a) := by
  unfold Gadget.reply; polytime

@[ptime] theorem ptime_shares (hG : PTime e G) (hs : PTime e s) (hβ : PTime e β) : PTime e fun a => (G a).shares (s a) (β a) := by
  unfold Gadget.shares; polytime

@[ptime] theorem ptime_chosen {k : ∀ a, Leaf (n a) (I a)} (hG : PTime e G) (hβ : PTime e β) (hk : PTime e k) :
    PTime e fun a => (G a).chosen (β a) (k a) := by
  unfold Gadget.chosen; polytime

@[ptime] theorem ptime_hold (hG : PTime e G) (hβ : PTime e β) (hp : PTime e pairs) :
    PTime e fun a => (G a).hold (β a) (pairs a) := by
  unfold Gadget.hold; polytime

end SymmetricActions.Cards
