import Superquadratic.Parameters
import Superquadratic.Tautologies.Meaning
import Superquadratic.UpperBounds.Buckets
/-!
# A named record obeys its constraints

The address of a record is not known, so each of these proofs goes through the N addresses, with a short argument for
each. Following a record along its route takes one such pass for each hash table.
-/
namespace Superquadratic.UpperBounds
open ProofSystems.Frege Derives
variable [Parameters]

/-- The record lies at its address in hash table number ℓ of the site x. -/
def storedAt (x : Site) (ℓ : ℕ) (θ : Record) : Formula Variable := lookup (address ℓ θ) fun a => liesIn θ ⟨x, ℓ, a⟩

/-- What (Bottom) asks of a tile. -/
def startsFromZero (θ : Record) : Formula Variable :=
  sameLabel (θ .here) (fun _ => constants 0) ⋏ sameLabel (θ .right) fun _ => constants 0

/-- What (Up) asks of a tile ϑ above θ. -/
def continues (θ ϑ : Record) : Formula Variable := sameLabel (ϑ .here) (θ .up) ⋏ sameLabel (ϑ .right) (θ .diagonal)

/-- The zero record at a site of the bottom row. -/
def bottomRecord (x : Site) : Record := firstIn ⟨x, 0, 0⟩ startsFromZero

/-- The record that θ points to, selected from the memory of the site above x. -/
def recordAbove (x : Site) (θ : Record) : Record := fun c part k =>
  lookup (address (7 * μ) θ) fun a => firstIn ⟨x.up, 0, a⟩ (continues θ) c part k

/-- The index that a record selects. -/
def indexOf (θ : Record) : Fin μ → Formula Variable := Fin.take μ (by omega) (address 0 θ)

/-- The word of the record is the entry of table t that it selects. -/
def holdsEntry (t : Fin 7) (θ : Record) : Formula Variable :=
  lookup (indexOf θ) fun j => equal (θ .here .f) fun k => .var (.table t j k)

instance : NeZero N := ⟨N_pos.ne'⟩

variable [Budget] {Γ : Context Variable} {A : Formula Variable} {d e ℓ : ℕ} {θ ϑ : Record} {x : Site} {a : Address}

/-- Every constraint follows by a short argument. -/
def Knows (d : ℕ) (Γ : Context Variable) : Prop := ∀ C ∈ constraints, Γ ⊢[1, d] C

theorem Knows.weaken (h : Knows d Γ) : Knows (d + 1) (Γ.assume A) := fun C hC => (h C hC).weaken

theorem Knows.site (h : Knows d Γ) (x : Site) (a : Address) : Γ ⊢[1, d] siteConstraint x a :=
  h _ (mem_constraints.2 (.inl ⟨x, a, rfl⟩))

variable [fit : MemoriesFit]

instance : Short (List.range (14 * μ + 1)) := ⟨by have := fit.positions_le; rw [List.length_range]; omega⟩
instance : Short (List.range (14 * μ)) := ⟨by have := fit.positions_le; rw [List.length_range]; omega⟩

theorem extensional_startsFromZero : Extensional startsFromZero := by unfold startsFromZero; extensional

theorem Named.extensional_continues (hθ : Named θ) : Extensional (continues θ) := by
  unfold continues; unfold Named at hθ; extensional

theorem Named.sized_liesIn (hθ : Named θ) (B : Bucket) : Sized 102 (liesIn θ B) := (extensional_liesIn B).sized hθ

theorem Named.sized_storedAt (hθ : Named θ) : Sized 104 (storedAt x ℓ θ) :=
  .lookup (fun _ => (hθ _ _ _).mono) fun _ => hθ.sized_liesIn _

theorem sized_bottomRecord (c part k) : Sized 105 (bottomRecord x c part k) :=
  sized_firstAmong extensional_startsFromZero c part k

theorem Named.sized_recordAbove (hθ : Named θ) (c part k) : Sized 107 (recordAbove x θ c part k) :=
  .lookup (fun _ => (hθ _ _ _).mono) fun _ => sized_firstAmong hθ.extensional_continues c part k

theorem Named.storedAt_iff (hθ : Named θ) (h : Γ ⊢[1, d] equal (address ℓ θ) (constants a)) :
    Γ ⊢[1, d + 125] storedAt x ℓ θ ⇔ liesIn θ ⟨x, ℓ, a⟩ :=
  lookup_iff (f := fun a => liesIn θ ⟨x, ℓ, a⟩) h.mono fun _ => (hθ.sized_liesIn _).mono

namespace Knows

/-- By (Routing), a record that lies in a bucket is at its own address. -/
theorem stored (hΓ : Knows d Γ) (hθ : Named θ) (hℓ : ℓ ≤ 14 * μ) (lies : Γ ⊢[1, e] liesIn θ ⟨x, ℓ, a⟩) :
    Γ ⊢[1, max d e + 300] storedAt x ℓ θ :=
  have own := ((hΓ.site x a).left.left.all_elim ℓ (List.mem_range.2 (by omega))).everyIn_elim lies
  ((hθ.storedAt_iff own).symm.replace lies).mono

variable (hΓ : Knows 100 Γ) (hθ : Named θ)
include hΓ hθ

/-- **A pass through the addresses** at which a stored record may be. -/
theorem by_address (short : ∀ Δ a, Knows 102 Δ → Δ ⊢[1, 200] equal (address ℓ θ) (constants a) →
    Δ ⊢[1, 200] liesIn θ ⟨x, ℓ, a⟩ → Δ ⊢[1, 1900] A) : Γ ⊢[N, 2000] storedAt x ℓ θ ⇒ A := by
  rw [N_eq_two_pow]
  refine suppose hθ.sized_storedAt fun stored => Derives.by_cases (A := address ℓ θ) (fun _ => hθ _ _ _) fun a own => ?_
  exact (short _ a hΓ.weaken.weaken own.mono ((hθ.storedAt_iff own).replace stored.weaken).mono).mono

/-- (Routing), from one hash table to the next. -/
theorem passed_on (hℓ : ℓ < 14 * μ) : Γ ⊢[N, 2000] storedAt x ℓ θ ⇒ storedAt x (ℓ + 1) θ := by
  refine hΓ.by_address hθ fun Δ a hΔ _ lies => ?_
  have next := ((hΔ.site x a).left.right.all_elim ℓ (List.mem_range.2 hℓ)).everyIn_elim lies
  refine excluded_middle (hθ.sized_liesIn ⟨x, ℓ + 1, a⟩) (fun stays => ?_) fun moves => ?_
  · exact (hΔ.weaken.stored hθ hℓ stays).mono
  · exact (hΔ.weaken.stored hθ hℓ (next.weaken.resolve moves)).mono

/-- (Routing), along the whole route. -/
theorem routed (h : Γ ⊢[N, d] storedAt x 0 θ) (hℓ : ℓ ≤ 14 * μ) (hd : 2000 ≤ d := by omega) :
    Γ ⊢[N, d + 2] storedAt x ℓ θ :=
  chain (storedAt x · θ) (by have := fit.positions_le; omega) h fun _ _ => (hΓ.passed_on hθ (by omega)).mono

/-- (Up): the record that θ points to is stored above, and continues θ. -/
theorem up (above : Named (recordAbove x θ)) :
    Γ ⊢[N, 2000] storedAt x (7 * μ) θ ⇒ storedAt x.up 0 (recordAbove x θ) ⋏ continues θ (recordAbove x θ) := by
  refine hΓ.by_address hθ fun Δ a hΔ own lies => ?_
  have first := someIn_elim ((hΔ.site x a).right.left.everyIn_elim lies) hθ.extensional_continues
  have same c part k : Δ ⊢[1, 225] firstIn ⟨x.up, 0, a⟩ (continues θ) c part k ⇔ recordAbove x θ c part k :=
    (lookup_iff (f := fun a => firstIn ⟨x.up, 0, a⟩ (continues θ) c part k) own
      fun _ => (sized_firstAmong hθ.extensional_continues c part k).mono).symm
  exact ((hΔ.stored above (Nat.zero_le _) ((extensional_liesIn _ _ _ _ _ same).replace first.left)).and
    ((hθ.extensional_continues _ _ _ _ same).replace first.right)).mono

/-- (Side). The record on the right is at the address that θ points to, so one pass is enough. -/
theorem side (hϑ : Named ϑ) : Γ ⊢[N, 2000] storedAt x (14 * μ) θ ⇒
    storedAt x.right 0 ϑ ⋏ sameLabel (ϑ .here) (θ .right) ⇒ sameLabel (ϑ .up) (θ .diagonal) := by
  refine hΓ.by_address hθ fun Δ a hΔ own lies => ?_
  refine suppose (hϑ.sized_storedAt.and (.all fun _ => .equal (fun _ => (hϑ _ _ _).mono) fun _ => (hθ _ _ _).mono))
    fun given => ?_
  have own' := all_intro (l := List.finRange (7 * μ)) (d := 300) (f := fun k => address 0 ϑ k ⇔ constants a k) fun k => by
    have pointer := own.weaken (A := storedAt x.right 0 ϑ ⋏ sameLabel (ϑ .here) (θ .right)) |>.bit k
    rw [address, ite_eq_right (by omega), ite_eq_right (by omega)] at pointer
    rw [address, ite_eq_left (Nat.zero_le _)]
    exact ((given.right.label_bit .id _).trans pointer).mono
  unfold Named at hθ
  exact (((hΔ.site x a).right.right.left.everyIn_elim lies).weaken.everyIn_elim
    ((hϑ.storedAt_iff own').replace given.left) |>.mp given.right).mono

/-- (Sum). -/
theorem sum : Γ ⊢[N, 2000] storedAt x 0 θ ⇒
    equal (θ .up .f) fun k => plus (plus (θ .here .f k) (θ .here .g k)) (θ .right .g k) :=
  hΓ.by_address hθ fun _ a hΔ _ lies => ((hΔ.site x a).right.right.right.left.everyIn_elim lies).mono

/-- (Top), at a site that has no table. -/
theorem top_zero (hx : x.height.val = H)
    (zero : ∀ j, (if x = topMiddle x.zone then entryAt x.zone j else constants 0) = constants 0) :
    Γ ⊢[N, 2000] storedAt x 0 θ ⇒ equal (θ .here .f) (constants 0) := by
  refine hΓ.by_address hθ fun Δ a hΔ _ lies => ?_
  have top := (hΔ.site x a).right.right.right.right.left
  rw [ite_eq_left hx, Condition.top, zero] at top
  exact (top.everyIn_elim lies).mono

/-- (Top), at the site of table t. -/
theorem top_entry (hx : x.height.val = H) {t : Fin 7}
    (table : ∀ j, (if x = topMiddle x.zone then entryAt x.zone j else constants 0) = fun k => .var (.table t j k)) :
    Γ ⊢[N, 2000] storedAt x 0 θ ⇒ holdsEntry t θ := by
  refine hΓ.by_address hθ fun Δ a hΔ own lies => ?_
  have top := (hΔ.site x a).right.right.right.right.left
  rw [ite_eq_left hx, Condition.top, table] at top
  have index : Δ ⊢[1, 209] equal (indexOf θ) (constants (firstBits a)) := all_intro fun k => own.bit _
  exact ((lookup_iff (f := fun j => equal (θ .here .f) fun k => .var (.table t j k)) index
    fun _ => .equal (fun _ => (hθ _ _ _).mono) fun _ => .var).symm.replace (top.everyIn_elim lies)).mono

omit hθ in
/-- (Bottom). -/
theorem bottom (hx : x.height.val = 0) (named : Named (bottomRecord x)) :
    Γ ⊢[1, 2000] storedAt x 0 (bottomRecord x) ⋏ startsFromZero (bottomRecord x) := by
  have bottom := (hΓ.site x 0).right.right.right.right.right
  rw [ite_eq_left hx] at bottom
  have first := someIn_elim bottom extensional_startsFromZero
  exact ((hΓ.stored named (Nat.zero_le _) first.left).and first.right).mono

end Knows
end Superquadratic.UpperBounds
