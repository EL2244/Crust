import Superlinear.Balancing.Walks
import Superlinear.Networks.Merge

/-! # The rotation map of a network

Once the wire ends at each node have been named by ports, a network with all its sites is a graph in the sense of
`Balancing/Walks.lean`. Its rotation map commutes with translations of the sites, so every site has the same walks. The
load of a walk depends on few bits of the data. -/

noncomputable section
namespace Superlinear.Network
open Complexity Finset Translations Function Walks
variable {G Δ Port : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] {N : Network G Δ}

namespace Ports
variable (P : N.Ports Port) (A : Translations G Δ)

/-- Given a wire, its site and one of its two ends: the node, its site and the port at which this end is attached. -/
def socket (x : (N.Wire × G) × Bool) : (N.Node × G) × Port :=
  ((N.node (x.1.1, x.2), x.1.2 - N.offset (x.1.1, x.2)), P.port (x.1.1, x.2))

theorem socket_injective : Injective P.socket := by
  rintro ⟨⟨e, a⟩, s⟩ ⟨⟨e', a'⟩, s'⟩ same
  simp only [socket, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (P.distinct _ _ same.1.1 same.2)
  simpa using same

/-- The other end of the wire at a port. An unused port leads back to itself. -/
def rot : (N.Node × G) × Port → (N.Node × G) × Port := extend P.socket (fun x => P.socket (x.1, !x.2)) id

/-- The load of the wire at a port. -/
def loadAt (δ : Δ) : (N.Node × G) × Port → ℕ :=
  extend P.socket (fun x => N.load x.1.1 (A.act x.1.2 δ)) fun _ => 0

@[simp] theorem rot_socket (x) : P.rot (P.socket x) = P.socket (x.1, !x.2) := P.socket_injective.extend_apply ..

@[simp] theorem loadAt_socket (δ : Δ) (x) : P.loadAt A δ (P.socket x) = N.load x.1.1 (A.act x.1.2 δ) :=
  P.socket_injective.extend_apply ..

theorem socket_shift (e : N.Wire) (a b : G) (s : Bool) :
    (((P.socket ((e, a), s)).1.1, (P.socket ((e, a), s)).1.2 + b), (P.socket ((e, a), s)).2) =
      P.socket ((e, a + b), s) := by
  simp only [socket, sub_add_eq_add_sub]

/-- A port is used at all sites or at none. -/
theorem used_or_unused (h : (N.Node × G) × Port) :
    (∃ x, P.socket x = h) ∨ ∀ b, ¬∃ x, P.socket x = ((h.1.1, b), h.2) :=
  or_iff_not_imp_left.2 fun unused b ⟨x, hx⟩ =>
    unused ⟨((x.1.1, x.1.2 + (h.1.2 - b)), x.2), by rw [← socket_shift, hx]; simp⟩

theorem rot_unused {h} (unused : ¬∃ x, P.socket x = h) : P.rot h = h := extend_apply' _ _ _ unused

theorem loadAt_unused {h} (unused : ¬∃ x, P.socket x = h) (δ : Δ) : P.loadAt A δ h = 0 := extend_apply' _ _ _ unused

theorem rot_rot : Involutive P.rot := fun h => by
  rcases P.used_or_unused h with ⟨x, rfl⟩ | unused
  · simp
  · rw [P.rot_unused (h := h) (unused _), P.rot_unused (h := h) (unused _)]

/-- Both ends of a wire see the same load. -/
theorem loadAt_rot (δ : Δ) (h) : P.loadAt A δ (P.rot h) = P.loadAt A δ h := by
  rcases P.used_or_unused h with ⟨x, rfl⟩ | unused
  · simp
  · rw [P.rot_unused (h := h) (unused _)]

theorem rot_shift (b : G) (h : (N.Node × G) × Port) :
    P.rot ((h.1.1, h.1.2 + b), h.2) = (((P.rot h).1.1, (P.rot h).1.2 + b), (P.rot h).2) := by
  rcases P.used_or_unused h with ⟨⟨⟨e, a⟩, s⟩, rfl⟩ | unused
  · simp only [rot_socket, socket_shift]
  · rw [P.rot_unused (h := h) (unused _), P.rot_unused (unused _)]

theorem loadAt_shift (δ : Δ) (b : G) (h : (N.Node × G) × Port) :
    P.loadAt A δ ((h.1.1, h.1.2 + b), h.2) = P.loadAt A (A.act b δ) h := by
  rcases P.used_or_unused h with ⟨⟨⟨e, a⟩, s⟩, rfl⟩ | unused
  · simp only [loadAt_socket, socket_shift, act_act]
  · rw [P.loadAt_unused A (h := h) (unused _), P.loadAt_unused A (unused _)]

/-- The loads at the ports of a node add up to the load of the node. -/
theorem sum_loadAt [Fintype Port] (δ : Δ) (v : N.Node × G) :
    ∑ p, P.loadAt A δ (v, p) = N.nodeLoad A v.1 (A.act v.2 δ) := by
  symm
  refine sum_of_injOn P.port (fun i hi i' hi' => P.distinct i i' ((mem_ends.1 hi).trans (mem_ends.1 hi').symm))
    (fun _ _ => mem_univ _) (fun p _ other => ?_) fun i here => ?_
  · refine P.loadAt_unused A ?_ δ
    rintro ⟨x, hx⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    exact other ⟨(x.1.1, x.2), mem_ends.2 rfl, rfl⟩
  · rw [show (v, P.port i) = P.socket ((i.1, N.offset i + v.2), i.2) by simp [socket, mem_ends.1 here],
      loadAt_socket, act_act]

/-! ## Walks in a network -/

variable {R : ℕ}

theorem walk_shift (b : G) (ts : List (Fin R)) (v : N.Node × G) (η) :
    walk P.rot ts ((v.1, v.2 + b), η) =
      (((walk P.rot ts (v, η)).1.1, (walk P.rot ts (v, η)).1.2 + b), (walk P.rot ts (v, η)).2) :=
  (walk_map P.rot 0 (f := fun v => (v.1, v.2 + b)) (fun v p => P.rot_shift b (v, p)) ts v η).1

theorem start_shift (e : N.Wire) (a b : G) (t : Fin R) (η) : start P.rot (P.socket ((e, a + b), false)) t η =
    (fun x => ((x.1.1, x.1.2 + b), x.2)) (start P.rot (P.socket ((e, a), false)) t η) := by
  rw [← socket_shift]
  exact P.walk_shift ..

/-- Every site finds the good walks of its wires by the same rule, from its own view of the data. -/
theorem good_shift [Fintype Port] (δ : Δ) (M : ℕ) (e : N.Wire) (a : G) :
    good P.rot (P.loadAt A (A.act a δ)) R M (P.socket ((e, 0), false)) =
      good P.rot (P.loadAt A δ) R M (P.socket ((e, a), false)) := by
  refine filter_congr fun p _ => ?_
  conv_rhs => rw [← zero_add a, start_shift]
  rw [(walk_map P.rot (P.loadAt A δ) (f := fun v => (v.1, v.2 + a)) (fun v p => P.rot_shift a (v, p)) _ _ _).2]
  simp only [loadAt_shift]

/-- If the load of a wire reads `c` bits of the data, the load of a walk reads `c` bits for each step. -/
theorem walkLoad_reads {c : ℕ} (reads : ∀ e, Reads c (N.load e)) (ts : List (Fin R)) (x) :
    Reads (ts.length * c) fun δ => walkLoad P.rot (P.loadAt A δ) ts x := by
  have one (h) : Reads c (P.loadAt A · h) := by
    rcases P.used_or_unused h with ⟨x, rfl⟩ | unused
    · simpa using (reads x.1.1).comp (A.wiring x.1.2)
    · simpa only [P.loadAt_unused A (h := h) (unused _)] using Reads.const 0
  induction ts generalizing x with
  | nil => exact .const 0
  | cons t ts ih =>
    exact (((one _).pair (ih _)).map fun n => n.1 + n.2).mono (by rw [List.length_cons, Nat.succ_mul]; omega)

end Ports
end Superlinear.Network
