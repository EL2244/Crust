import PathHiding.Garbling.GateByGate

/-!
# The small garbling (Section 11.1)

A circuit has a hidden input `h`, and a public input `x` that the garbler does not know. For each position of `x` the
garbler prepares two *shares*, one for each value of that bit. The shares for the actual bits of `x` reveal the output and
nothing else.

A garbled gate depends on at most one bit of `x`. It is put into the shares for that position, or for the first position
if there is none. In the paper, labels supply the pads of the public inputs. Here they will encrypt the shares.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace PathHiding.Garbling
open Complexity Cryptography

instance : Nonempty (Idx F2) := ⟨()⟩
instance {X Y : Type} [Bits X] [Bits Y] [h : Nonempty (Idx Y)] : Nonempty (Idx (X × Y)) := h.map Sum.inr

section
variable {ι κ : Type} (C : Netlist ι κ)

/-- Enough bits to name the nodes. -/
def nameBits : ℕ := (Nat.card (Node C)).log2 + 1

def nameCount : ℕ := 2 ^ nameBits C

theorem card_node_le : Nat.card (Node C) ≤ 2 ^ nameBits C := Nat.lt_log2_self.le

@[small_rule] theorem nameCount_le : nameCount C ≤ 2 * (Nat.card (Node C) + 1) := by
  rw [nameCount, nameBits]
  generalize Nat.card (Node C) = n
  rcases n.eq_zero_or_pos with rfl | pos
  · simp
  · have := Nat.log2_self_le pos.ne'
    omega

@[small_rule] theorem two_pow_nameBits_le : 2 ^ nameBits C ≤ nameCount C := le_rfl

@[small_rule] theorem nameBits_le : nameBits C ≤ nameCount C := Nat.lt_two_pow_self.le

/-- A list of garbled gates, with zeros in place of those that belong to other shares. -/
abbrev Share (N : ℕ) (C : Netlist ι κ) : Type := Fin (nameCount C) → GarbledGate N

end

section
variable {ι ι' κ : Type} [Finite ι] [Finite ι'] [Finite κ] [Coded ι] [Coded ι'] [Coded κ] {N : ℕ} (G : Generator N)
  (C : Netlist (ι ⊕ ι') κ)

open Classical in
/-- The position whose shares hold the gate `j`. -/
def owner (j : Str (nameBits C)) : Option ι' :=
  ((allOf ι').find? fun ξ => decide (node C j = .inl (.inl (.inr ξ)))).elim (allOf ι').head? some

open Classical in
/-- The part of the garbling `W` that belongs to the position `ξ`. -/
def part (W : Str (nameBits C) → GarbledGate N) (ξ : ι') : Share N C :=
  fun i => if owner C (bin _ i) = some ξ then W (bin _ i) else 0

/-- The share for the value `v` at the position `ξ`. The key gives the coins. -/
def share (h : ι → F2) (key : Str N) (ξ : ι') (v : F2) : Share N C :=
  part C (garbleCircuit G C (Sum.elim h fun _ => v) fun g => prf G (GateSecret N) key g) ξ

def combine (shares : ι' → Share N C) : κ → F2 :=
  evaluate G C fun j : Str (nameBits C) => (owner C j).elim 0 fun ξ => shares ξ ⟨num j, num_lt j⟩

/-- The shares for the bits of `x` are the parts of one garbling, with the input `(h, x)`. -/
theorem share_eq (h : ι → F2) (key : Str N) (x : ι' → F2) (ξ : ι') :
    share G C h key ξ (x ξ) = part C (garbleCircuit G C (Sum.elim h x) (prf G (GateSecret N) key)) ξ := by
  classical
  refine funext fun i => ite_congr rfl (fun own => congrArg (garbleGate _ _ _ _) (table_congr C ?_)) fun _ => rfl
  rintro (_ | ξ') eq
  · rfl
  · rw [owner, eq] at own
    generalize found : List.find? _ (allOf ι') = o at own
    cases o with
    | none => simpa using List.find?_eq_none.1 found ξ' (mem_allOf _)
    | some η =>
      obtain rfl : ξ' = η := by simpa using List.find?_some found
      exact congrArg x (Option.some.inj own).symm

variable {G C} in
theorem combine_share [Nonempty ι'] {h : ι → F2} {key : Str N} {x : ι' → F2} :
    (combine G C fun ξ => share G C h key ξ (x ξ)) = C.run (Sum.elim h x) := by
  refine (congrArg (evaluate G C) (funext fun j => ?_)).trans
    (evaluate_garbleCircuit G (card_node_le C) _ (prf G (GateSecret N) key))
  obtain ⟨ξ, own⟩ : ∃ ξ, owner C j = some ξ := by
    unfold owner
    cases List.find? _ (allOf ι') with
    | none => exact ⟨_, List.head?_eq_some_head (List.ne_nil_of_mem (mem_allOf (Classical.arbitrary ι')))⟩
    | some ξ => exact ⟨ξ, rfl⟩
  simp only [own, Option.elim_some, share_eq, part, bin_num, ite_true]

end

/-- **Equation (11.6).** Two hidden inputs that give the same output at `x` have alike shares for `x`. -/
theorem share_alike {j : ℕ} : ∃ e, ∀ {A : Budget} {ι ι' κ : Type} [Finite ι] [Finite ι'] [Finite κ] [Coded ι] [Coded ι']
    [Coded κ] {N : ℕ} {G : Generator N} {C : Netlist (ι ⊕ ι') κ} {h h' : ι → F2} {x : ι' → F2}, SecureGenerator A G →
      AtMost A.size j (Nat.card ι + Nat.card ι' + C.1 + Nat.card κ) → C.run (Sum.elim h x) = C.run (Sum.elim h' x) →
        (law fun key ξ => share G C h key ξ (x ξ)) ∼[A, e] law fun key ξ => share G C h' key ξ (x ξ) := by
  apply Exists.intro
  intro A ι ι' κ _ _ _ _ _ _ N G C h h' x hG size same
  have few := ((AtMost.const 2).mul (size.add (.const 3))).of_le (m := nameCount C)
    ((nameCount_le C).trans_eq (by rw [card_node, Nat.card_sum]))
  have cells : AtMost A.size j (Nat.card ι') := size.of_le (by omega)
  have simulated (h : ι → F2) :=
    (((prf_alike.choose_spec hG (GateSecret N) (by small) few).map (fun ω => garbleCircuit G C (Sum.elim h x) ω)
      (by small)).trans (garbleCircuit_alike.choose_spec hG (card_node_le C) few _)).map (part C) (by small)
  simp only [share_eq]
  exact (simulated h).trans (same ▸ (simulated h').symm)

@[small_rule] theorem small_share : ∃ e, ∀ {ι ι' κ : Type} [Finite ι] [Finite ι'] [Finite κ] [Coded ι] [Coded ι'] [Coded κ]
    {N : ℕ} (G : Generator N) (C : Netlist (ι ⊕ ι') κ) (ξ : ι') (v : F2),
      Small (N + G.1 + nameCount C) e fun p : (ι → F2) × Str N => share G C p.1 p.2 ξ v := by small

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {ι ι' κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (ι' a)] [∀ a, Coded (κ a)]
  [∀ a, Finite (ι a)] [∀ a, Finite (ι' a)] [∀ a, Finite (κ a)] {N : α → ℕ} {G : ∀ a, Generator (N a)}

section
variable {C : ∀ a, Netlist (ι a) (κ a)} (hC : PTime e C) (hι : Listed e ι)
include hC hι

@[ptime] theorem ptime_nameBits : PTime e fun a => nameBits (C a) := (PTime.natCard (listed_node hC hι)).log2.succ

@[ptime] theorem ptime_nameCount : PTime e fun a => nameCount (C a) :=
  .powNat (.const 2) (ptime_nameBits hC hι)
    (((PBound.const 2).mul ((listed_node hC hι).pbound_card.add (.const 1))).of_le fun a => nameCount_le (C a))

theorem listed_names : Listed e fun a => Str (nameBits (C a)) := .cube (ptime_nameBits hC hι) (ptime_nameCount hC hι).pbound

end

variable {C : ∀ a, Netlist (ι a ⊕ ι' a) (κ a)}

@[ptime] theorem ptime_owner {j : ∀ a, Str (nameBits (C a))} (hC : PTime e C) (hι : Listed e ι) (hι' : Listed e ι')
    (hj : PTime e j) : PTime e fun a => owner (C a) (j a) := by
  have := ptime_node hC (hι.sum hι') (listed_names hC (hι.sum hι')) hj
  unfold owner
  ptime

@[ptime] theorem ptime_share {h : ∀ a, ι a → F2} {key : ∀ a, Str (N a)} {ξ : ∀ a, ι' a} {v : α → F2} (hG : PTime e G)
    (hC : PTime e C) (hι' : Listed e ι') (hh : PTime e h) (hkey : PTime e key) (hξ : PTime e ξ) (hv : PTime e v) :
    PTime e fun a => share (G a) (C a) (h a) (key a) (ξ a) (v a) := by
  have hι := hh.listed
  have := PTime.of_listed_fin hkey.listed
  have := listed_names hC (hι.sum hι')
  have : PSpace e fun a => GateSecret (N a) := by ptime
  have : PTime (ext e fun a => Fin (nameCount (C a))) fun p => wiring (C p.1) (bin (nameBits (C p.1)) p.2) := by ptime
  unfold share part garbleCircuit garble garbleGate garbleWith
  ptime

@[ptime] theorem ptime_combine {shares : ∀ a, ι' a → Share (N a) (C a)} (hN : PTime e N) (hG : PTime e G) (hC : PTime e C)
    (hι : Listed e ι) (hκ : Listed e κ) (h : PTime e shares) : PTime e fun a => combine (G a) (C a) (shares a) := by
  have hι' := h.listed
  have := listed_names hC (hι.sum hι')
  have := pbound_two_pow this
  unfold combine
  ptime

end PathHiding.Garbling
