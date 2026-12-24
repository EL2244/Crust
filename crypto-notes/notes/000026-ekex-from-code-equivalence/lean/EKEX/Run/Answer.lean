import EKEX.Run.Signs

/-! # A round, with the opening in sight

We describe Bob's answer and Alice's relay by what they do to the code and, separately, to the opening. Bob first makes the
*wide* code, which has all his new coordinates. He masks it and changes the value, and only then merges the pairs. -/

noncomputable section
namespace EKEX.Schedule
open Matrix Run
variable (S : Schedule) (r : ℕ) {p : ℕ} [Modulus p]

/-- The code of round `r` has a size that the proof can handle. -/
def Sized : Prop :=
  (S.length r + S.excess r) % 2 = 0 ∧ 600 ≤ S.hullDim r ∧ S.length r ≤ 10000

/-- Bob's and Alice's moves lead from the size of round `r` to that of the next round. -/
def Steps : Prop :=
  S.excess r ≤ S.excess (r + 1) ∧ S.added r + S.setAside r = S.joined r + S.punctured r + 2 * S.pairs r ∧
    (S.pairs r = 0 ∨ S.excess r ≤ 0) ∧ S.added r + S.setAside r ≤ 250

def Valid : Prop := S.last ≤ 127 ∧ (∀ r ≤ S.last, S.Sized r) ∧ ∀ r < S.last, S.Steps r

instance : Decidable (S.Sized r) := by unfold Sized; infer_instance
instance : Decidable (S.Steps r) := by unfold Steps; infer_instance
instance : Decidable S.Valid := by unfold Valid; infer_instance

/-- A code together with an opening. -/
abbrev Opened (p : ℕ) [Modulus p] : Type := Code p (S.Coord r) × (S.Coord r → ZMod p)

/-- The coordinates while Bob masks: the pairs to be reduced, the coordinates to be punctured, and those of the next round. -/
abbrev Wide : Type := (Fin (S.pairs r) × Bool) ⊕ Fin (S.punctured r) ⊕ S.Coord (r + 1)

/-- The matrix that takes an opening to the opening of the wide code. -/
def widening (b : Fin (S.added r) → S.Coord r → ZMod p) : Matrix (S.Wide r) (S.Coord r) (ZMod p) := of fun
  | .inl k => S.temporary r b (S.joined r + S.punctured r + 2 * k.1 + k.2.toNat)
  | .inr (.inl k) => S.temporary r b (S.joined r + k)
  | .inr (.inr (.inl i)) => Pi.single (.inl i) 1
  | .inr (.inr (.inr j)) => S.keptEntry r b j

def wideMask (g : Mask (S.n (r + 1))) : Signed (S.Wide r) := after _ (after _ (after _ g))

/-- Applies `M` to the value. -/
def wideTurn (M : Matrix (Fin S.marked) (Fin S.marked) (ZMod p)) : (S.Wide r → ZMod p) →ₗ[ZMod p] S.Wide r → ZMod p :=
  let value := LinearMap.funLeft (ZMod p) (ZMod p) fun j : Fin S.marked => (.inr (.inr (.inl j)) : S.Wide r)
  let rows : S.Wide r → (S.Wide r → ZMod p) →ₗ[ZMod p] ZMod p
    | .inr (.inr (.inl i)) => LinearMap.proj (φ := fun _ => ZMod p) i ∘ₗ M.mulVecLin ∘ₗ value
    | i => LinearMap.proj (φ := fun _ => ZMod p) i
  LinearMap.pi rows

/-- Merges each pair into one coordinate. -/
def merge : (S.Wide r → ZMod p) →ₗ[ZMod p] S.Deleted r ⊕ S.Coord (r + 1) → ZMod p :=
  let entry (i : S.Wide r) : (S.Wide r → ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.proj i
  let rows : S.Deleted r ⊕ S.Coord (r + 1) → (S.Wide r → ZMod p) →ₗ[ZMod p] ZMod p := Sum.elim
    (fun k : Fin (S.punctured r + S.pairs r) => if h : k < S.punctured r then entry (.inr (.inl ⟨k, h⟩)) else
      entry (.inl (⟨k - S.punctured r, by omega⟩, false)) + (ι : ZMod p) • entry (.inl (⟨k - S.punctured r, by omega⟩, true)))
    fun i => entry (.inr (.inr i))
  LinearMap.pi rows

/-- The coordinates that join the unmarked ones. -/
def joining : Finset (Fin (S.n (r + 1))) := {j | j.1 < S.joined r}

def bobMasks : Law (Mask (S.n (r + 1))) := uniformOn fun g => ∀ j ∈ S.joining r, g.1 j = j ∧ g.2 j = false

/-- The opening that Alice would relay if Bob did not mask: it has the value `v`, and 1 where a coordinate has joined. -/
def carried (v : Fin S.marked → ZMod p) (z : S.Coord r → ZMod p) : S.Coord (r + 1) → ZMod p :=
  Sum.elim v fun j => if j < S.joined r then 1 else S.unit r (j - S.joined r + S.setAside r) ⬝ᵥ z

/-- Bob's message, from his frame, the old opening `z`, the opening `y` that Alice would relay, and the masked wide code. -/
def replyOf (b : Fin (S.added r) → S.Coord r → ZMod p) (z : S.Coord r → ZMod p) (y : S.Coord (r + 1) → ZMod p)
    (Y : Code p (S.Wide r)) : S.Reply r p where
  joined j := S.temporary r b j
  deleted := S.deletedEntry r b
  commitment := commit (push (S.merge r) Y) <| Sum.elim (fun k => S.deletedEntry r b k ⬝ᵥ z)
    (y + Sum.elim (0 : Fin S.marked → ZMod p) fun j : Fin _ => if j < S.joined r then S.temporary r b j ⬝ᵥ z - 1 else 0)

/-- Bob's answer when he turns the value `v` into `M *ᵥ v + c`, together with the opening that Alice would relay. -/
def answer (M : Matrix (Fin S.marked) (Fin S.marked) (ZMod p)) (c : Fin S.marked → ZMod p) (o : S.Opened r p) :
    Law (S.Reply r p × (S.Coord (r + 1) → ZMod p)) :=
  (randomFrame o.1 (S.added r)).bind fun b => (S.bobMasks r).map fun g =>
    let y := g.apply (S.carried r (M *ᵥ (o.2 ∘ Sum.inl) + c) o.2)
    (S.replyOf r b o.2 y (push (S.wideTurn r M) (push (signed (S.wideMask r g)) (push (S.widening r b).mulVecLin o.1))), y)

/-- A uniform mask on a code and its opening. -/
def remask (o : S.Opened r p) : Law (S.Opened r p) := law fun g : Mask (S.n r) => (push (signed (after _ g)) o.1, g.apply o.2)

/-- Alice relays an answer, adding `v` to its value. -/
def relayed (v : Fin S.marked → ZMod p) (a : S.Reply r p × (S.Coord (r + 1) → ZMod p)) : Law (S.Opened (r + 1) p) :=
  S.remask (r + 1) (a.1.commitment.code.restrict Sum.inr, a.2 + Sum.elim v 0)

theorem bob_linear (M : Matrix (Fin S.marked) (Fin S.marked) (ZMod p)) (b g) (z : S.Coord r → ZMod p) :
    S.merge r (S.wideTurn r M (signed (S.wideMask r g) (S.widening r b *ᵥ z))) =
      Sum.elim (fun k => S.deletedEntry r b k ⬝ᵥ z)
        (g.apply (Sum.elim (M *ᵥ (z ∘ Sum.inl)) fun j => S.keptEntry r b j ⬝ᵥ z)) := by
  ext (k | i | j)
  · by_cases h : k.1 < S.punctured r <;>
      simp [merge, wideTurn, wideMask, after, signsAfter, widening, mulVec, deletedEntry, h, add_dotProduct]
  · show (M *ᵥ fun j => sign false * (Pi.single (Sum.inl j) 1 ⬝ᵥ z)) i = (M *ᵥ fun j => z (.inl j)) i
    simp only [sign_false, one_mul, single_dotProduct]
  · rfl

/-- Bob's message is the one described here. -/
theorem reply_commit (bob : BobScript p S.marked) (o : S.Opened r p) :
    S.reply r bob (commit o.1 o.2) = (S.answer r (bob.turn r) (bob.shift r) o).map Prod.fst := by
  rw [reply, answer, Law.bind_map]
  refine Law.bind_congr _ fun b => ?_
  rw [Law.map_map, uniformOn_congr (Q := fun g : Mask _ => ∀ j ∈ S.joining r, g.1 j = j ∧ g.2 j = false)
    fun _ => by simp [joining]]
  refine Law.map_congr_support _ fun g hg => congrArg (Reply.mk _ _) ?_
  have fixed := (mem_support_uniformOn ⟨(1, fun _ => false), fun _ _ => ⟨rfl, rfl⟩⟩).1 hg
  simp only [push_push]
  refine (map_commit _ fun z => ?_).trans (congrArg _ ?_)
  · refine Eq.trans ?_ (congrArg (· + _) (S.bob_linear r (bob.turn r) b g z)).symm
    ext (k | i | j) <;> simp [Mask.apply, mulVec, dotProduct]
  · ext (k | i | j)
    · rfl
    · simp [Mask.apply, carried]
    · by_cases h : j.1 < S.joined r
      · simp [Mask.apply, carried, keptEntry, h, fixed j (by simpa [joining])]
      · have : ¬(g.1 j).1 < S.joined r := fun lt => h (g.1.injective (fixed _ (by simpa [joining] using lt)).1 ▸ lt)
        simp [Mask.apply, carried, keptEntry, h, this]

/-- And so is the commitment that Alice relays. -/
theorem relay_answer {M c} {o : S.Opened r p} {a} (h : a ∈ (S.answer r M c o).support) (v : Fin S.marked → ZMod p) :
    S.relay r v o.2 a.1 = (S.relayed r v a).map fun o' => commit o'.1 o'.2 := by
  obtain ⟨b, y, Y, rfl⟩ : ∃ b y Y, a = (S.replyOf r b o.2 y Y, y) := by
    obtain ⟨b, -, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨g, -, rfl⟩ := Law.mem_support_map.1 h
    exact ⟨_, _, _, rfl⟩
  rw [relay, relayed, remask, law_map]
  refine law_congr fun g => ?_
  simp only [replyOf, delete_commit]
  refine (map_commit (signed (after _ g)) fun x => by simp only [mask_eq, map_add, zero_add]).trans
    (congrArg _ (congrArg _ ?_))
  ext (i | j)
  · simp
  · by_cases h : j.1 < S.joined r <;> simp [h, add_assoc]

end EKEX.Schedule
