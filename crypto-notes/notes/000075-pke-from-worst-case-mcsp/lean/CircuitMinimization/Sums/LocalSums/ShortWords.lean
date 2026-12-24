import CircuitMinimization.Sums.Garbling.Boxes
import CircuitMinimization.Sums.LocalSums.Planted

/-! # Words as short as keys

Both possible values of every word are published in a pair of boxes, in random order. The new word says which box is the right one and
holds its key. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums.LocalSum
open Pke Finset
open Pke.Kdm (Str)
open CircuitMinimization.Sums.Garbling

variable {C : Cipher} {D : Type} [Fintype D] {cost n b w : ℕ} (S : LocalSum C D cost n b w)

instance : Fintype S.Address := Fintype.ofFinite _

theorem card_address : Fintype.card S.Address ≤ 2 ^ b :=
  card_le_two_pow_len.trans (Nat.pow_le_pow_right two_pos S.short_addresses)

/-- The public string with the boxes. -/
abbrev Boxed : Type := S.Pub × (S.Q × S.Address → F2 → Box C S.Word)

/-- The decoder opens one box for each table. -/
def openBoxes (p : S.Boxed × (S.X → F2) × (S.Q → F2 × C.Key)) : S.X → C.Key :=
  S.dec (p.1.1, p.2.1, fun q => unbox ((p.2.2 q).2, p.1.2 (q, S.address p.2.1 q) (p.2.2 q).1))

/-- The coins of the boxes and their keys, the old coins, and the order of the boxes. -/
abbrev BoxedCoins : Type :=
  ((S.Q × S.Address → F2 → BoxCoins C S.Word) × (S.Q × S.Address → F2 → C.Key)) × S.Ω × (S.Q × S.Address → F2)

def boxed (ρ : S.BoxedCoins) : S.Boxed := (S.pub ρ.2.1, boxes ρ.1.1 ρ.1.2 fun e c => S.word ρ.2.1 e.1 e.2 (c + ρ.2.2 e))

def key (ρ : S.BoxedCoins) (q : S.Q) (p : S.Address) (c : F2) : F2 × C.Key := (c + ρ.2.2 (q, p), ρ.1.2 (q, p) (c + ρ.2.2 (q, p)))

theorem boxed_planted (β : D → F2) :
    IsPlanted C (Fintype.card (S.Q × S.Address) * (2 * (C.t * (len S.Word + 1))) + cost)
      (law fun ρ => ((S.boxed ρ, fun q p => S.key ρ q p (β (S.index ρ.2.1 q p))), S.labels ρ.2.1))
      (fun o x => S.openBoxes (o.1, x, fun q => o.2 q (S.address x q))) fun x => x S.out = ∑ j, β j := by
  -- If both boxes hold the right word, we have only rewritten the old instance.
  have ideal := IsPlanted.mixture fun ρ :
      ((S.Q × S.Address → F2 → BoxCoins C S.Word) × (S.Q × S.Address → F2 → C.Key)) × (S.Q × S.Address → F2) =>
    (S.planted β).rewrite (decode' := fun o x => S.openBoxes (o.1, x, fun q => o.2 q (S.address x q)))
      (fun o => ((o.1, boxes ρ.1.1 ρ.1.2 fun e _ => o.2 e.1 e.2), fun q p => (ρ.2 (q, p), ρ.1.2 (q, p) (ρ.2 (q, p)))))
      ((IsShift.id.fst.prodMk (shift_boxes _ (.const _) (by fun_prop))).prodMk (.const _))
      fun o x => by simp only [openBoxes, boxes, unbox_box]
  have near := near_mix fun ρ : S.Ω × (S.Q × S.Address → F2) =>
    near_map (boxes_hide_given (C := C) (fun e => β (S.index ρ.1 e.1 e.2) + ρ.2 e) fun e c => S.word ρ.1 e.1 e.2 (c + ρ.2 e))
      (fun z => (((S.pub ρ.1, z.2), fun q p => (β (S.index ρ.1 q p) + ρ.2 (q, p), z.1 (q, p))), S.labels ρ.1)) (by fun_prop)
  simp only [LinearBits.add_add_cancel_right] at near
  refine ideal.of_near (near_of near (rearrange (fun p => (p.2, p.1)) fun p => (p.2, p.1)) (Eq.symm ?_))
  refine rearrange (fun p => ((p.2, fun e => β (S.index p.1.1 e.1 e.2) + p.1.2 e), p.1.1))
    (fun p => ((p.2, fun e => β (S.index p.2 e.1 e.2) + p.1.2 e), p.1.1)) (fun _ => rfl) (fun p => ?_) fun p => ?_
  all_goals simp only [LinearBits.add_add_cancel_left]

theorem shorten (S : LocalSum C D cost n b w) {y : ℕ} (hn : n ≤ y) (hb : 2 ^ b ≤ y) (hw : w ≤ y) (ht : C.t ≤ y) :
    Nonempty (LocalSum C D (2 * cost + y ^ 6) n b (C.lam + 1)) := by
  have large : 24 ≤ y := C.long_keys.trans (C.lam_le.trans ht)
  have hQ := S.few_tables.trans hn
  have hA := S.card_address.trans hb
  have hA' : len S.Address ≤ y := S.short_addresses.trans (Nat.lt_two_pow_self.le.trans hb)
  have hW := S.short_words.trans hw
  have hB : len (Box C S.Word) ≤ y ^ 3 := (len_box C S.Word).trans (by monomial_bound large)
  have opening : HasCirc (fun (p : ((S.Q × S.Address → F2 → Box C S.Word) × (S.Q → F2 × C.Key)) × (S.Q → S.Address)) q =>
      unbox ((p.1.2 q).2, p.1.1 (q, p.2 q) (p.1.2 q).1)) (y ^ 6) := by
    have pair := (wires fun p : (S.Address → F2 → Box C S.Word) × S.Address × F2 × C.Key => p.1).lookup (wires fun p => p.2.1)
    have one := circ_unbox.comp ((wires fun p : (S.Address → F2 → Box C S.Word) × S.Address × F2 × C.Key => p.2.2.2).prodMk
      (circ_choose pair (wires fun p => p.2.2.1)))
    refine (HasCirc.pi_const fun q : S.Q => one.comp
      (wires fun p : ((S.Q × S.Address → F2 → Box C S.Word) × (S.Q → F2 × C.Key)) × (S.Q → S.Address) =>
        (fun a => p.1.1 (q, a), p.2 q, p.1.2 q))).mono ?_
    count_bits
    monomial_bound large
  have x := wires fun p : S.Boxed × (S.X → F2) × (S.Q → F2 × C.Key) => p.2.1
  have circuit := S.circuit.comp (HasCirc.prodMk (wires fun p => p.1.1)
    (x.prodMk (opening.comp (HasCirc.prodMk (wires fun p => (p.1.2, p.2.2)) (S.address_circuit.comp x)))))
  have error : Fintype.card (S.Q × S.Address) * (2 * (C.t * (len S.Word + 1))) ≤ y ^ 6 := by count_bits; monomial_bound large
  have length : len (S.Q × S.Address → F2 → Box C S.Word) ≤ y ^ 6 := by count_bits; monomial_bound large
  exact ⟨{ X := S.X, Q := S.Q, Pub := .of S.Boxed, Address := S.Address, Word := .of (F2 × C.Key), Ω := .of S.BoxedCoins,
           pub := S.boxed, index := fun ρ => S.index ρ.2.1, word := S.key, labels := fun ρ => S.labels ρ.2.1, out := S.out,
           address := S.address, dec := S.openBoxes, planted := fun β => (S.boxed_planted β).weaken (by omega),
           few_tables := S.few_tables, short_addresses := S.short_addresses,
           short_words := show len (F2 × C.Key) ≤ _ by count_bits; omega,
           short := len_prod.trans_le (Nat.add_le_add (S.short.trans (by omega)) length), few_bits := S.few_bits.trans (by omega),
           address_circuit := S.address_circuit.mono (by omega), circuit := circuit.mono (by omega) }⟩

end CircuitMinimization.Sums.LocalSum
