import Superquadratic.Tautologies.Meaning
import Superquadratic.Hiding.Potentials
import Superquadratic.Hiding.RegularLikely
/-!
# Each version satisfies the constraints of its zone (Lemma 9.5)

If no bucket overflows, the variables store exactly the tiles of the given labelings. Then (Routing) and (Up) hold for any
labelings, and (Side) holds if their identifiers differ. (Sum) holds for every potential, (Top) holds for the decoys
and for a version in its own zone, and the version supplies (Bottom).
-/
namespace Superquadratic
variable [Parameters] {W : World} {T : Tables} {D : Finset Labeling} {x : Site}

theorem tablesOf_assignment : tablesOf (assignment T D) = T := by
  funext t j k
  exact toBit_decide _

/-- A bucket that does not overflow stores the tiles that it receives. -/
theorem mem_stored_assignment {B : Bucket} (fits : (received D B).card ≤ 21 * μ + 1) {θ : Tile} :
    θ ∈ stored (assignment T D) B ↔ θ ∈ received D B := by
  rw [← Finset.mem_toList, List.mem_iff_getElem]
  simp only [stored, Set.mem_ofPred_eq, assignment, listing, ite_eq_left fits, toBit_decide, decide_eq_true_eq]
  constructor
  · rintro ⟨p, lt, rfl⟩
    exact ⟨p, lt, by rw [List.getElem?_eq_getElem lt]; rfl⟩
  · rintro ⟨p, lt, rfl⟩
    exact ⟨⟨p, by rw [Finset.length_toList] at lt; omega⟩, lt, by rw [List.getElem?_eq_getElem lt]; rfl⟩

private theorem card_received_insert (l : Labeling) (B : Bucket) :
    (received (insert l D) B).card ≤ (received D B).card + 1 := by
  rw [received, Finset.image_insert, Finset.filter_insert]
  split
  exacts [Finset.card_insert_le _ _, Nat.le_succ _]

/-- From one hash table to the next, an address changes in at most one bit. -/
private theorem address_succ (θ : Tile) (ℓ : ℕ) :
    address (ℓ + 1) θ = address ℓ θ ∨ address (ℓ + 1) θ = toggle ℓ (address ℓ θ) := by
  have other (k : Fin (7 * μ)) (ne : k.val ≠ ℓ % (7 * μ)) : address (ℓ + 1) θ k = address ℓ θ k := by
    have first : ℓ ≠ k := fun h => ne (by rw [h, Nat.mod_eq_of_lt k.2])
    have second : ℓ ≠ k + 7 * μ := fun h => ne (by rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt k.2])
    simp only [address, show ℓ + 1 ≤ k ↔ ℓ ≤ k by omega, show ℓ + 1 ≤ k + 7 * μ ↔ ℓ ≤ k + 7 * μ by omega]
  refine or_iff_not_imp_left.2 fun changes => funext fun k => ?_
  obtain ⟨k', differs⟩ := Function.ne_iff.1 changes
  unfold toggle
  split
  next h =>
    obtain rfl : k = k' := Fin.ext (h.trans (by_contra fun ne => differs (other k' (Ne.symm ne))))
    exact (by decide : ∀ a a' : Bit, a ≠ a' → a = a' + 1) _ _ differs
  next h => exact other k h

/-- The tile of a labeling at x satisfies (Sum) and (Top). -/
structure CorrectAt (T : Tables) (l : Labeling) (x : Site) : Prop where
  sum : l x.up .f = l x .f + l x .g + l x.right .g
  top : x.height.val = H → l x .f = if x = topMiddle x.zone then entry T x.zone (firstBits (pointer (l x .id))) else 0

/-- (Sum) holds for any potential, so it is enough to have the top row of a decoy. -/
theorem correctAt_Λ {p Ψ : Site → Word} {σ : ZMod width → Word}
    (top : x.height.val = H → Ψ x + Ψ x.right + σ x.column = topRow T p x.column) : CorrectAt T (Λ p Ψ σ) x where
  sum := by
    show Ψ x.up + Ψ x.right.up + σ x.column = Ψ x + Ψ x.right + σ x.column + (Ψ x + Ψ x.up) + (Ψ x.right + Ψ x.right.up)
    linear_combination -ZModModule.add_self (Ψ x + Ψ x.right)
  top high := by
    refine ((top high).trans topRow_column).trans (ite_congr ?_ (fun middle => ?_) fun _ => rfl)
    · simp only [Site.eq_topMiddle_iff, high, true_and, and_true]
    · rw [selected, ← middle]; rfl

theorem correctAt_decoy (d : Seed) : CorrectAt T (decoy T d) x :=
  correctAt_Λ (σ := topRow T d.1) fun high => by simp [Site.right, high]

theorem correctAt_version (seed : Seed) {ζ : State} (hx : x.zone = ζ.zone) : CorrectAt T (version T seed ζ) x := by
  have := cylinder_large
  rw [version_eq]
  refine correctAt_Λ fun high => ?_
  have index : selected (fun v => plantedIds seed v + indexShift ζ.zone ζ.index v) ζ.zone =
      selected seed.1 ζ.zone + ζ.index := by
    have above : 1 < (topMiddle ζ.zone).height.val := show 1 < H by omega
    rw [← selected_add_indexShift, selected, plantedIds, ite_eq_left above]; rfl
  have high' : x.right.height.val = H := high
  rw [topRow_eq_step (x := x) (by rw [Site.dist_self]; omega), hx, index]
  simp only [plantedPotential, high, high', lt_irrefl, and_false, ite_false, firstDigits_top, entry_renumbered,
    Pi.zero_apply]
  linear_combination ZModModule.add_self ζ.sum

/-- The tiles of labelings that are correct at x, have different identifiers, and of which one starts from zero satisfy
the constraints for x. -/
theorem conditions_of_labelings {S : Bucket → Set Tile}
    (mem : ∀ B θ, θ ∈ S B ↔ (∃ l ∈ D, tile l B.site = θ) ∧ address B.stage θ = B.address)
    (correct : ∀ l ∈ D, CorrectAt T l x) (distinct : ∀ l ∈ D, ∀ l' ∈ D, l x.right .id = l' x.right .id → l = l')
    (zero : ∃ l ∈ D, ∀ y : Site, y.height.val = 0 → l y = 0) (a : Address) : Conditions T S x a := by
  constructor <;> simp only [mem]
  case at_address => exact fun _ _ _ h => h.2
  case passed_on =>
    rintro ℓ - θ ⟨source, rfl⟩
    exact (address_succ θ ℓ).imp (⟨source, ·⟩) (⟨source, ·⟩)
  case up =>
    rintro _ ⟨⟨l, hl, rfl⟩, rfl⟩
    exact ⟨tile l x.up, ⟨⟨l, hl, rfl⟩, by rw [address_zero, address_middle]; rfl⟩, rfl, rfl⟩
  case side =>
    rintro _ ⟨⟨l, hl, rfl⟩, -⟩ _ ⟨⟨l', hl', rfl⟩, -⟩ same
    rw [distinct l' hl' l hl (congrFun same .id)]; rfl
  case sum =>
    rintro _ ⟨⟨l, hl, rfl⟩, -⟩
    exact (correct l hl).sum
  case top =>
    rintro high _ ⟨⟨l, hl, rfl⟩, rfl⟩
    rw [address_zero]
    exact (correct l hl).top high
  case bottom =>
    obtain ⟨l, hl, zero⟩ := zero
    refine fun low => ⟨tile l x, ⟨⟨l, hl, rfl⟩, ?_⟩, zero x low, zero x.right low⟩
    rw [address_zero, show tile l x .here = 0 from zero x low]; rfl

theorem version_bottom (seed : Seed) (ζ : State) (low : x.height.val = 0) : version T seed ζ x = 0 := by
  have := cylinder_large
  have potential (v : Site) (low : v.height.val ≤ 1) (X : Word) :
      plantedPotential seed v + firstDigits (v.height / w) X = 0 := by
    rw [plantedPotential, ite_eq_right (by omega), firstDigits_low (by omega), add_zero]
  have here := potential x (by omega)
  have right := potential x.right (low.le.trans zero_le_one)
  have up := potential x.up (by simp [Site.up, low])
  have not_top : x ≠ topMiddle ζ.zone := fun h => by have := Site.eq_topMiddle_iff.1 h; omega
  funext part
  cases part <;> simp only [version, Λ, here, right, up] <;> simp [plantedIds, low, not_top]

/-- **Lemma 9.5.** In the regular case, the background and the version of a state satisfy the constraints of its zone, -/
theorem World.Regular.satisfies_site (h : W.Regular) {ζ : State} {x : Site} (hx : x.zone = ζ.zone) (a : Address) :
    (siteConstraint x a).eval (assignment W.tables (insert (W.version ζ) W.background)) = true := by
  have each {Q : Labeling → Prop} (version : Q (W.version ζ)) (decoys : ∀ i, Q (decoy W.tables (W.decoySeeds i))) :
      ∀ l ∈ insert (W.version ζ) W.background, Q l :=
    (Finset.forall_mem_insert ..).2 ⟨version, fun l hl => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl; exact decoys i⟩
  rw [eval_siteConstraint, tablesOf_assignment]
  refine conditions_of_labelings (fun B θ => ?_) (each (correctAt_version _ hx) fun _ => correctAt_decoy _) ?_
    ⟨_, Finset.mem_insert_self _ _, fun _ => version_bottom _ ζ⟩ a
  · rw [mem_stored_assignment ((card_received_insert _ B).trans (Nat.succ_le_succ (h.room B))), received,
      Finset.mem_filter, Finset.mem_image]
  · exact each (each (fun _ => rfl) fun i same => (h.versions_distinct _ i ζ same.symm).elim) fun i =>
      each (fun same => (h.versions_distinct _ i ζ same).elim) fun i' same => by rw [h.decoys_distinct _ i i' same]

/-- and also (Tables). -/
theorem World.Regular.satisfies_tables (h : W.Regular) (D : Finset Labeling) (j : Fin 7 → Index) :
    (tablesConstraint j).eval (assignment W.tables D) = true := by
  rw [eval_tablesConstraint, tablesOf_assignment]
  exact h.legal j

end Superquadratic
