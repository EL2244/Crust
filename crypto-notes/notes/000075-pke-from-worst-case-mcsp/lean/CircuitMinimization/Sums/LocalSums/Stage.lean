import CircuitMinimization.Sums.LocalSums.Shares
import CircuitMinimization.Sums.LocalSums.ShortWords

/-! # One stage

Shares H for D and a local sum S for their positions give a local sum for D. The decoder of the shares needs a few sums over all positions,
and one copy of S makes each of them a hidden bit.

A word of such a copy depends on the term at one secret position, which is a weighted sum of the bits of the share that the hidden bits
select there. We replace the word by one new word for every cell at that position, in a randomly shifted order. The new word is linear in
the share and lies under a one-time pad. A garbling tells the decoder the place of the selected cell, and just enough about its pad to
recover the old word. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace CircuitMinimization.Sums.Stage
open Pke Finset
open Pke.Kdm (Str)
open CircuitMinimization.Sums.Garbling

variable {C : Cipher} {D : Type} [Fintype D] {positions cellLength sums y cost n b w : ℕ} {H : Shares C D positions cellLength sums y}
  (S : LocalSum C H.Θ cost n b w)

/-- A word of one of the copies of S. -/
abbrev Entry : Type := (H.I × S.Q) × S.Address

/-- The hidden bits of the shares, and the place of the selected cell for every entry. -/
abbrev Own : Type := H.X ⊕ Entry S × Idx H.Cell
abbrev Hidden : Type := Own S ⊕ H.I × S.X

/-- Labels and coins for the copies, then the shifts and the pads. -/
abbrev Secrets : Type := ((Own S → F2 → C.Key) × (H.I → S.Ω)) × (Entry S → H.Cell) × (Entry S → H.Cell → H.U → S.Word)
abbrev Message : Type := (Own S → C.Key) × (Entry S → S.Word)

variable {S}

/-! ## What the reduction writes -/

def own (x : H.X → F2) (place : Entry S → H.Cell) : Own S → F2 := Sum.elim x fun j => bit j.2 (place j.1)

def weighted (x : H.X → F2) (W : H.U → S.Word) : S.Word := ∑ u, when (H.weight x u) (W u)

def position (ω : H.I → S.Ω) (e : Entry S) : H.Θ := S.index (ω e.1.1) e.1.2 e.2
def oldWord (ω : H.I → S.Ω) (e : Entry S) : F2 → S.Word := S.word (ω e.1.1) e.1.2 e.2

/-- The share that is stored at the place k of the entry e. -/
def source (ρ : Secrets S) (e : Entry S) (k : H.Cell) : H.Θ × H.Cell := (position ρ.1.2 e, k + ρ.2.1 e)

/-- The place of the share that x selects. -/
def place (ρ : Secrets S) (x : H.X → F2) (e : Entry S) : H.Cell := H.cell x (position ρ.1.2 e) + ρ.2.1 e

def newWord (ρ : Secrets S) (e : Entry S) (k : H.Cell) (share : H.I → H.U → F2) (u : H.U) : S.Word :=
  when (share e.1.1 u) (oldWord ρ.1.2 e 0 + oldWord ρ.1.2 e 1) + ρ.2.2 e k u

/-- The function that is garbled. -/
def message (ρ : Secrets S) (x : H.X → F2) : Message S :=
  (fun a => ρ.1.1 a (own x (place ρ x) a), fun e => oldWord ρ.1.2 e 0 + weighted x (ρ.2.2 e (place ρ x e)))

def labels (ρ : Secrets S) : Hidden S → F2 → C.Key := Sum.elim ρ.1.1 fun a => S.labels (ρ.1.2 a.1) a.2

/-- The garbled value and the new word add up to the old word. -/
theorem weighted_pad (x : H.X → F2) (old : F2 → S.Word) (N : H.U → F2) (R : H.U → S.Word) :
    old 0 + weighted x R = old (∑ u, H.weight x u * N u) + weighted x fun u => when (N u) (old 0 + old 1) + R u := by
  have term (u : H.U) : when (H.weight x u) (when (N u) (old 0 + old 1) + R u) =
      when (H.weight x u * N u) (old 0 + old 1) + when (H.weight x u) (R u) := by
    rcases F2.eq_zero_or_one (H.weight x u) with h | h <;> simp [h]
  simp only [weighted, term, sum_add_distrib]
  rw [← when_sum, apply_eq old (∑ u, H.weight x u * N u), add_assoc, LinearBits.add_add_cancel_left]

/-! ## The decoder -/

abbrev outer (x : Hidden S → F2) : H.X → F2 := fun a => x (.inl (.inl a))
abbrev copy (x : Hidden S → F2) (i : H.I) : S.X → F2 := fun a => x (.inr (i, a))
def hiddenPlace (x : Hidden S → F2) (e : Entry S) : H.Cell := (bitsEquiv H.Cell).symm fun j => x (.inl (.inr (e, j)))

def address (x : Hidden S → F2) (q : H.I × S.Q) : S.Address × H.Cell :=
  (S.address (copy x q.1) q.2, hiddenPlace x (q, S.address (copy x q.1) q.2))

variable {ι : Type} [Fintype ι] {φ : (H.X → F2) → ι → F2} {g : ℕ} (G : Garbling C φ (.of (Message S)) g)

abbrev Input : Type := (H.Pub × (H.I → S.Pub) × G.Ct) × (Hidden S → F2) × (H.I × S.Q → H.U → S.Word)

/-- The decoder takes the sums from the hidden bits, gets the labels of the shares, and evaluates the garbling. -/
def receive (p : Input G) : Message S :=
  G.eval (outer p.2.1, H.dec (p.1.1, outer p.2.1, fun i => copy p.2.1 i S.out), p.1.2.2)

/-- Then it recovers the words that a copy reads, and runs the decoder of that copy. -/
def decodeCopy (p : Input G) (m : Entry S → S.Word) (i : H.I) : S.X → C.Key :=
  S.dec (p.1.2.1 i, copy p.2.1 i, fun q => m ((i, q), S.address (copy p.2.1 i) q) + weighted (outer p.2.1) (p.2.2 (i, q)))

def decode (p : Input G) (m : Message S) : Hidden S → C.Key := Sum.elim m.1 fun a => decodeCopy G p m.2 a.1 a.2

def decoder (p : Input G) : Hidden S → C.Key := decode G p (receive G p)

/-! ## Security -/

/-- The new instance, made from the shares and the garbling. -/
def assemble (ρ : Secrets S) (z : (H.Pub × (H.Θ × H.Cell → H.I → H.U → F2)) × G.Ct) :
    ((H.Pub × (H.I → S.Pub) × G.Ct) × (H.I × S.Q → S.Address × H.Cell → H.U → S.Word)) × (Hidden S → F2 → C.Key) :=
  (((z.1.1, fun i => S.pub (ρ.1.2 i), z.2), fun q p u => newWord ρ (q, p.1) p.2 (z.1.2 (source ρ (q, p.1) p.2)) u), labels ρ)

theorem shift_assemble (ρ : Secrets S) : IsShift (assemble G ρ) := by
  unfold assemble newWord
  fun_prop

section
variable (o : H.Pub × (H.Θ × H.Cell → H.I → H.U → F2)) (x : H.X → F2) (η : G.Ξ)

/-- The bits that the copy i has to sum, if the shares o are planted at x. -/
def term (i : H.I) (θ : H.Θ) : F2 := ∑ u, H.weight x u * o.2 (θ, H.cell x θ) i u

/-- The simulated garbling. -/
def fake (m : Message S) : G.Ct := G.simulate η x (H.dec (o.1, x, fun i => ∑ θ, term o x i θ)) m

/-- The public part of the new instance, written from the places and new words κ, the selected labels Λ, and the public parts T of the copies. -/
def simulated (κ : (Entry S → H.Cell) × (Entry S → H.Cell → H.U → S.Word)) (Λ : Own S → C.Key)
    (T : H.I → S.Pub × (S.Q → S.Address → S.Word)) :
    (H.Pub × (H.I → S.Pub) × G.Ct) × (H.I × S.Q → S.Address × H.Cell → H.U → S.Word) :=
  ((o.1, fun i => (T i).1, fake G o x η (Λ, fun e => (T e.1.1).2 e.1.2 e.2 + weighted x (κ.2 e (κ.1 e)))), fun q p => κ.2 (q, p.1) p.2)

theorem shift_simulated (κ Λ) : IsShift (simulated G o x η κ Λ) := by
  have pubs : IsShift fun (T : H.I → S.Pub × (S.Q → S.Address → S.Word)) i => (T i).1 := by fun_prop
  have words : IsShift fun T : H.I → S.Pub × (S.Q → S.Address → S.Word) =>
      (Λ, fun e : Entry S => (T e.1.1).2 e.1.2 e.2 + weighted x (κ.2 e (κ.1 e))) := by fun_prop
  have faking : IsShift (fake G o x η) := G.simulate_shift η x _
  exact ((IsShift.const _).prodMk (pubs.prodMk (faking.comp words))).prodMk (.const _)

/-- If the copies have the right sums among their hidden bits, then the decoder hands each of them its old words. -/
theorem decode_simulated (κ Λ T) (x' : H.I × S.X → F2) (sums : ∀ i, x' (i, S.out) = ∑ θ, term o x i θ) :
    decoder G ((simulated G o x η κ Λ T).1, Sum.elim (own x κ.1) x',
        fun q => (simulated G o x η κ Λ T).2 q (address (Sum.elim (own x κ.1) x') q)) =
      Sum.elim Λ fun a =>
        S.dec ((T a.1).1, fun b => x' (a.1, b), fun q => (T a.1).2 q (S.address (fun b => x' (a.1, b)) q)) a.2 := by
  have received (pub words m) : receive G ((o.1, pub, fake G o x η m), Sum.elim (own x κ.1) x', words) = m :=
    (congrArg (fun s => G.eval (x, H.dec (o.1, x, s), fake G o x η m)) (funext sums)).trans (G.correct η x _ m)
  have places (e : Entry S) : hiddenPlace (Sum.elim (own x κ.1) x') e = κ.1 e :=
    Faithful.inj (funext fun j => bit_bitsEquiv_symm j _)
  simp only [decoder, simulated, received, decode, decodeCopy, address, places]
  exact congrArg (Sum.elim Λ) (funext fun a => congrArg (fun words => S.dec ((T a.1).1, fun b => x' (a.1, b), words) a.2)
    (funext fun q => LinearBits.add_add_cancel_right ..))

/-- The places and the new words are uniform, because the shifts and the pads are. Given these, the message at x is determined by the old
words for the terms. -/
theorem law_assemble : (law fun ρ => assemble G ρ (o, fake G o x η (message ρ x))) =
    law fun p : ((Entry S → H.Cell) × (Entry S → H.Cell → H.U → S.Word)) × (Own S → F2 → C.Key) × (H.I → S.Ω) =>
      (simulated G o x η p.1 (fun a => p.2.1 a (own x p.1.1 a))
        (fun i => (S.pub (p.2.2 i), fun q a => S.word (p.2.2 i) q a (term o x i (S.index (p.2.2 i) q a)))), labels (p.2, p.1)) := by
  let words (ρ : Secrets S) (e : Entry S) (k : H.Cell) (u : H.U) : S.Word := newWord ρ e k (o.2 (source ρ e k)) u
  have shifted (ρ : Secrets S) : message ρ x = (fun a => ρ.1.1 a (own x (place ρ x) a),
      fun e => oldWord ρ.1.2 e (term o x e.1.1 (position ρ.1.2 e)) + weighted x (words ρ e (place ρ x e))) := by
    refine Prod.ext rfl (funext fun e => (weighted_pad x _ (o.2 (position ρ.1.2 e, H.cell x (position ρ.1.2 e)) e.1.1) _).trans ?_)
    refine congrArg (_ + weighted x ·) (funext fun u => ?_)
    simp only [words, newWord, source, place, LinearBits.add_add_cancel_right]
  refine rearrange (fun ρ : Secrets S => ((place ρ x, words ρ), ρ.1))
    (fun p => (p.2, place (p.2, p.1) x, words (p.2, place (p.2, p.1) x, p.1.2)))
    (fun ρ => congrArg (fun m => assemble G ρ (o, fake G o x η m)) (shifted ρ))
    (fun ρ => Prod.ext rfl (Prod.ext (funext fun e => ?_) (funext₂ fun e k => funext fun u => ?_)))
    fun p => Prod.ext (Prod.ext (funext fun e => ?_) (funext₂ fun e k => funext fun u => ?_)) rfl
  all_goals simp only [words, newWord, source, place, LinearBits.add_add_cancel_left]

end

/-- The shares are planted at some x, so the garbling reveals only the message at x, and then the copies are planted too. -/
theorem planted (c : Secrets S → ι → Message S) (spans : ∀ ρ x, ∑ i, when (φ x i) (c ρ i) = message ρ x) (β : D → F2) :
    IsPlanted C (6 + g + Fintype.card H.I * cost)
      (law fun p : (Secrets S × G.Ω) × H.Ω => assemble G p.1.1
        ((H.pub p.2, fun k => H.share p.2 k (β (H.index p.2 k))), G.garble p.1.2 (H.labels p.2, c p.1.1)))
      (fun o x => decoder G (o.1, x, fun q => o.2 q (address x q))) fun x => outer x H.out = ∑ j, β j := by
  refine (H.planted β).garbled G c (assemble G) (shift_assemble G) fun o x η sum => ?_
  have copies := IsPlanted.mixture fun κ : (Entry S → H.Cell) × (Entry S → H.Cell → H.U → S.Word) =>
    (IsPlanted.copies fun i => S.planted (term o x i)).extend (own x κ.1) (simulated G o x η κ) (shift_simulated G o x η κ)
      (decode' := fun o x => decoder G (o.1, x, fun q => o.2 q (address x q))) (good' := fun x => outer x H.out = ∑ j, β j)
      (fun _ => sum) (decode_simulated G o x η κ)
  exact copies.of_eq ((law_congr fun ρ => congrArg (fun m => assemble G ρ (o, fake G o x η m)) (spans ρ x)).trans (law_assemble G o x η))

end CircuitMinimization.Sums.Stage
