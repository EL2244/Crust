import TwoWayAutomata.Cover

/-!
# The loss doubles with every seven lanes (Section 5)

Eight edges at a hub make sixteen edges from sources to targets. We add the sixteen one at a time, and count in two ways
how many dimensions the fixed space loses.
-/

namespace TwoWayAutomata

open BoolMatrix LinearRelation Module Finset

variable {F V H : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V]

variable (F V) in
/-- In every linear cover on `V` for at least `h` lanes, and for every choice of lifts, the loss of an edge is at least
`c`. This plays the part of the inequality `c(h) ≥ c` of Section 2. -/
def EdgesLose (h c : ℕ) : Prop :=
  ∀ {H : Type} [Finite H] (C : LinearCover F V H) {e a : LinearRelation F V} {u v : H},
    h ≤ Nat.card H → C.IdempotentLift e 1 → u ≠ v → C.Lifts a (addEdge u v) → c ≤ loss e a

/-- An edge can complete a path, so it cannot be spliced in unnoticed, and its loss is at least one. -/
theorem edgesLose_one (h : ℕ) : EdgesLose F V h 1 := by
  intro H _ C e a u v _ he huv ha
  refine Nat.pos_of_ne_zero fun zero => huv ?_
  have unnoticed := C.reverses he.lifts (he.sandwich ha) (le_sandwich_of_loss_eq_zero he.idempotent zero)
  exact BoolMatrix.mem_one.1 (unnoticed (by simp))

/-! ## The hub -/

/-- `n` sources, `n` targets, and one more lane `z`. Doubling takes `n = 4`. -/
structure Hub (H : Type) (n : ℕ) where
  (sources targets : Finset H) (z : H)
  card_sources : #sources = n
  card_targets : #targets = n
  disjoint : ∀ u ∈ sources, u ∉ targets
  z_notMem_sources : z ∉ sources
  z_notMem_targets : z ∉ targets

namespace Hub

theorem nonempty [Finite H] (h : 9 ≤ Nat.card H) : Nonempty (Hub H 4) := by
  let lane : Fin 9 ↪ H := (Fin.castLEEmb h).trans (Finite.equivFin H).symm.toEmbedding
  refine ⟨map lane {0, 1, 2, 3}, map lane {4, 5, 6, 7}, lane 8, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [card_map, forall_mem_map, mem_map'] <;> decide

variable {n : ℕ} (hub : Hub H n) {P : Finset (H × H)} {u v : H}

/-- The edges from sources to targets. -/
def edges : Finset (H × H) := hub.sources ×ˢ hub.targets

theorem card_edges : #hub.edges = n * n := by rw [edges, card_product, hub.card_sources, hub.card_targets]

/-- The paper's `Qᵢ`: the hub's lane is broken, the others run straight, and the edges in `P` have been added. -/
def stage (P : Finset (H × H)) : BoolMatrix H := breakLane hub.z ∪ P

theorem mem_stage {x y : H} : (x, y) ∈ hub.stage P ↔ (x = y ∧ x ≠ hub.z) ∨ (x, y) ∈ P := by simp [stage]

/-- The lanes that are left when we ignore the hub, the sources other than `u` and the targets other than `v`. -/
def remaining (u v : H) : Set H := {x | x = u ∨ x = v ∨ (x ≠ hub.z ∧ x ∉ hub.sources ∧ x ∉ hub.targets)}

/-- The lanes are distinct. -/
theorem separate : (∀ u ∈ hub.sources, u ∉ hub.targets) ∧ hub.z ∉ hub.sources ∧ hub.z ∉ hub.targets :=
  ⟨hub.disjoint, hub.z_notMem_sources, hub.z_notMem_targets⟩

variable {hub}

theorem ends_of_subset (hP : P ⊆ hub.edges) (x y : H) (h : (x, y) ∈ P) : x ∈ hub.sources ∧ y ∈ hub.targets :=
  mem_product.1 (hP h)

theorem stage_empty : hub.stage ∅ = breakLane hub.z := by simp [stage]

theorem stage_mul_stage [DecidableEq H] {P' : Finset (H × H)} (hP : P ⊆ hub.edges) (hP' : P' ⊆ hub.edges) :
    hub.stage P * hub.stage P' = hub.stage (P ∪ P') := by
  have := ends_of_subset hP
  have := ends_of_subset hP'
  have := hub.separate
  ext ⟨x, y⟩
  simp only [BoolMatrix.mem_mul, mem_stage, mem_union]
  constructor
  · grind
  · rintro (h | h | h)
    exacts [⟨x, by grind⟩, ⟨y, by grind⟩, ⟨x, by grind⟩]

theorem stage_idempotent (hP : P ⊆ hub.edges) : IsIdempotentElem (hub.stage P) := by
  classical
  rw [IsIdempotentElem, stage_mul_stage hP hP, union_self]

/-- **Equation (5.2).** A detour through the hub, between two copies of the current matrix, adds exactly one edge. -/
theorem detour [DecidableEq H] (hP : P ⊆ hub.edges) (huv : (u, v) ∈ hub.edges) :
    hub.stage P * (addEdge u hub.z * addEdge hub.z v) * hub.stage P = hub.stage (insert (u, v) P) := by
  have ends := ends_of_subset hP
  obtain ⟨hu, hv⟩ : u ∈ hub.sources ∧ v ∈ hub.targets := mem_product.1 huv
  have := hub.separate
  ext ⟨x, y⟩
  simp only [BoolMatrix.mem_mul, mem_addEdge, mem_stage, mem_insert, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨_, _, _, _, _⟩, _⟩
    grind
  · rintro (h | h | h)
    · exact ⟨x, ⟨x, by grind, x, by simp⟩, by grind⟩
    · exact ⟨v, ⟨u, by grind, hub.z, by simp⟩, by grind⟩
    · exact ⟨y, ⟨y, by grind, y, by simp⟩, by grind⟩

theorem stage_mem (hP : P ⊆ hub.edges) : hub.stage P ∈ elementary H := by
  classical
  induction P using Finset.induction with
  | empty => exact stage_empty (hub := hub) ▸ breakLane_mem _
  | insert p P _ ih =>
    obtain ⟨hp, hP⟩ := insert_subset_iff.1 hP
    obtain ⟨hu, hv⟩ := mem_product.1 hp
    rw [← detour (u := p.1) (v := p.2) hP hp]
    exact mul_mem (mul_mem (ih hP) (mul_mem (addEdge_mem (ne_of_mem_of_not_mem hu hub.z_notMem_sources))
      (addEdge_mem (ne_of_mem_of_not_mem hv hub.z_notMem_targets).symm))) (ih hP)

/-- Seven lanes are ignored. -/
theorem card_remaining [Finite H] {hub : Hub H 4} (huv : (u, v) ∈ hub.edges) :
    Nat.card H ≤ Nat.card (hub.remaining u v) + 7 := by
  classical
  obtain ⟨hu, hv⟩ : u ∈ hub.sources ∧ v ∈ hub.targets := mem_product.1 huv
  let ignored := insert hub.z (hub.sources.erase u ∪ hub.targets.erase v)
  have seven : #ignored ≤ 7 := (card_insert_le _ _).trans <| Nat.succ_le_succ <| (card_union_le _ _).trans <| by
    rw [card_erase_of_mem hu, card_erase_of_mem hv, hub.card_sources, hub.card_targets]
  have subset : (hub.remaining u v)ᶜ ⊆ ignored := fun x => by simp [remaining, ignored]; grind
  have := Set.ncard_le_ncard subset
  rw [Set.ncard_coe_finset] at this
  rw [← Set.ncard_add_ncard_compl (hub.remaining u v), Nat.card_coe_set_eq]
  omega

/-- Of these edges, only the one from `u` to `v` has both ends among the remaining lanes. -/
theorem eq_of_mem_remaining (huv : (u, v) ∈ hub.edges) {p : H × H} (hp : p ∈ hub.edges)
    (source : p.1 ∈ hub.remaining u v) (target : p.2 ∈ hub.remaining u v) : p = (u, v) := by
  obtain ⟨hu, hv⟩ : u ∈ hub.sources ∧ v ∈ hub.targets := mem_product.1 huv
  obtain ⟨hx, hy⟩ := mem_product.1 hp
  have := hub.separate
  simp only [remaining, Set.mem_ofPred_eq] at source target
  ext <;> grind

theorem z_notMem_remaining (huv : (u, v) ∈ hub.edges) : hub.z ∉ hub.remaining u v := by
  obtain ⟨hu, hv⟩ : u ∈ hub.sources ∧ v ∈ hub.targets := mem_product.1 huv
  have := hub.separate
  simp only [remaining, Set.mem_ofPred_eq]
  grind

end Hub

/-! ## The two counts -/

section
variable [Finite H] {C : LinearCover F V H} {n h c : ℕ}

/-- **The loss of one step** (Step 4). Keep a set `S` of lanes that has both ends of the new edge, but neither the hub
nor both ends of an earlier edge. On these lanes the step adds the first edge to the identity. -/
theorem EdgesLose.step [DecidableEq H] (ih : EdgesLose F V h c) {hub : Hub H n} {P : Finset (H × H)} {u v : H}
    (hP' : insert (u, v) P ⊆ hub.edges) {S : Set H} (wide : h ≤ Nat.card S) (hu : u ∈ S) (hv : v ∈ S) (hz : hub.z ∉ S)
    (gone : ∀ p ∈ P, p.1 ∈ S → p.2 ∉ S) {q q' : LinearRelation F V}
    (hq : C.IdempotentLift q (hub.stage P)) (hq' : C.Lifts q' (hub.stage (insert (u, v) P))) : c ≤ loss q q' := by
  obtain ⟨huv, hP⟩ := insert_subset_iff.1 hP'
  let u' : S := ⟨u, hu⟩
  let v' : S := ⟨v, hv⟩
  have distinct : u' ≠ v' := fun h =>
    hub.disjoint u (mem_product.1 huv).1 ((show u = v from congrArg Subtype.val h) ▸ (mem_product.1 huv).2)
  have before : (hub.stage P).restrict S = 1 := by
    ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have := gone (x, y)
    simp only [mem_restrict, Hub.mem_stage, BoolMatrix.mem_one, Subtype.mk.injEq]
    grind
  have after : (hub.stage (insert (u, v) P)).restrict S = addEdge u' v' := by
    ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have := gone (x, y)
    simp only [mem_restrict, Hub.mem_stage, mem_addEdge, mem_insert, Prod.mk.injEq, Subtype.mk.injEq, u', v']
    grind
  have absorbs : hub.stage P * hub.stage (insert (u, v) P) * hub.stage P = hub.stage (insert (u, v) P) := by
    rw [Hub.stage_mul_stage hP hP', union_eq_right.2 (subset_insert _ _), Hub.stage_mul_stage hP' hP,
      union_eq_left.2 (subset_insert _ _)]
  obtain ⟨C', f, b, hf, hb, hloss⟩ := hq.exists_restriction hq' (Hub.stage_mem hP) before absorbs
  exact (ih C' wide hf distinct (after ▸ hb)).trans hloss

omit [Finite H] in
/-- **The total loss** (Steps 2 and 3). Let each detour through the hub have a lift that fixes the space `Z`. Add the
edges in the order of `turn`. If the step that adds `p` loses at least `cost p`, then the number of equations that `Z`
imposes on `fix e` is at least the sum of the costs. -/
theorem Hub.sum_le_codim [DecidableEq H] (hub : Hub H n) {e : LinearRelation F V} (he : C.IdempotentLift e 1)
    {Z : Submodule F V}
    (detours : ∀ u ∈ hub.sources, ∀ v ∈ hub.targets, ∃ d, C.Lifts d (addEdge u hub.z * addEdge hub.z v) ∧ Z ≤ fix d)
    (turn cost : H × H → ℕ)
    (step : ∀ P p, insert p P ⊆ hub.edges → p ∉ P → (∀ p' ∈ P, turn p' ≤ turn p) → ∀ q q',
      C.IdempotentLift q (hub.stage P) → C.Lifts q' (hub.stage (insert p P)) → cost p ≤ loss q q') :
    ∑ p ∈ hub.edges, cost p ≤ codim (fix e) Z := by
  obtain ⟨x, hx⟩ := C.exists_lift (Hub.stage_mem (empty_subset hub.edges))
  let q₀ := (e * x * e)^ω
  have hq₀ : C.IdempotentLift q₀ (hub.stage ∅) :=
    LinearCover.Lifts.omega (by simpa using he.sandwich hx) (Hub.stage_idempotent (empty_subset _))
  -- As the edges are added, each one has its cost in dimensions, but the vectors of `Z` stay fixed.
  have chain (P : Finset (H × H)) (hP : P ⊆ hub.edges) :
      ∃ q, C.IdempotentLift q (hub.stage P) ∧ fix q ≤ fix q₀ ∧ fix q₀ ⊓ Z ≤ fix q ∧ ∑ p ∈ P, cost p ≤ loss q₀ q := by
    induction P using Finset.induction_on_max_value turn with
    | empty => exact ⟨q₀, hq₀, le_rfl, inf_le_left, by simp⟩
    | insert p P new last ihP =>
      obtain ⟨u, v⟩ := p
      obtain ⟨huv, hsub⟩ := insert_subset_iff.1 hP
      obtain ⟨q, hq, below, keeps, lost⟩ := ihP hsub
      obtain ⟨d, hd, hZ⟩ := detours u (mem_product.1 huv).1 v (mem_product.1 huv).2
      have hq' : C.IdempotentLift (q * d * q)^ω (hub.stage (insert (u, v) P)) :=
        LinearCover.Lifts.omega (Hub.detour hsub huv ▸ hq.sandwich hd) (Hub.stage_idempotent hP)
      have shrinks := fix_sandwich_omega_le hq.idempotent d
      refine ⟨_, hq', shrinks.trans below, fun ξ hξ => mem_fix_sandwich_omega (keeps hξ) (hZ hξ.2), ?_⟩
      rw [sum_insert new, add_comm, loss, ← codim_add_codim below shrinks]
      exact Nat.add_le_add lost (step P _ hP new last _ _ hq hq'.lifts)
  obtain ⟨q, -, -, keeps, lost⟩ := chain hub.edges Subset.rfl
  calc _ ≤ loss q₀ q := lost
    _ ≤ codim (fix q₀) Z := codim_anti_right keeps
    _ ≤ codim (fix e) Z := codim_mono_left (fix_sandwich_omega_le he.idempotent x)

/-- **Sixteen edges** (Steps 2 to 4). Let each of the sixteen detours through the hub have a lift that fixes the space
`Z`. If an edge on `h` lanes loses at least `c`, then `Z` imposes at least `16 c` equations on `fix e`. -/
theorem EdgesLose.sixteen (ih : EdgesLose F V h c) (hH : h + 7 ≤ Nat.card H) {hub : Hub H 4} {e : LinearRelation F V}
    (he : C.IdempotentLift e 1) {Z : Submodule F V}
    (detours : ∀ u ∈ hub.sources, ∀ v ∈ hub.targets, ∃ d, C.Lifts d (addEdge u hub.z * addEdge hub.z v) ∧ Z ≤ fix d) :
    16 * c ≤ codim (fix e) Z := by
  classical
  refine le_trans (by simp [hub.card_edges]) (hub.sum_le_codim he detours 0 (fun _ => c) ?_)
  -- With seven lanes ignored, each step adds the first edge to the identity.
  rintro P ⟨u, v⟩ hP' new - q q' hq hq'
  obtain ⟨huv, hP⟩ := insert_subset_iff.1 hP'
  exact EdgesLose.step ih hP' (Nat.le_of_add_le_add_right (hH.trans (Hub.card_remaining huv))) (.inl rfl)
    (.inr (.inl rfl)) (Hub.z_notMem_remaining huv)
    (fun p hp source target => new (Hub.eq_of_mem_remaining huv (hP hp) source target ▸ hp)) hq hq'

omit [Finite H] in
/-- **The edges at the hub** (Step 1). If every edge can be made with loss at most `c`, then `2 n c` equations are
enough for a vector to be fixed by all the detours through the hub. With four sources and four targets this is `8 c`. -/
theorem Hub.exists_detours (hub : Hub H n) {e : LinearRelation F V}
    (cheap : ∀ u v, u ≠ v → ∃ a, C.Lifts a (addEdge u v) ∧ loss e a ≤ c) :
    ∃ Z : Submodule F V, codim (fix e) Z ≤ 2 * n * c ∧
      ∀ u ∈ hub.sources, ∀ v ∈ hub.targets, ∃ d, C.Lifts d (addEdge u hub.z * addEdge hub.z v) ∧ Z ≤ fix d := by
  have : Nonempty (LinearRelation F V) := ⟨1⟩
  choose! into hinto cinto using fun u (hu : u ∈ hub.sources) =>
    cheap u hub.z (ne_of_mem_of_not_mem hu hub.z_notMem_sources)
  choose! out hout cout using fun v (hv : v ∈ hub.targets) =>
    cheap hub.z v (ne_of_mem_of_not_mem hv hub.z_notMem_targets).symm
  refine ⟨(hub.sources.inf fun u => fix (into u)) ⊓ hub.targets.inf fun v => fix (out v), ?_, fun u hu v hv => ?_⟩
  · calc _ ≤ #hub.sources * c + #hub.targets * c :=
          (codim_inf_le ..).trans (Nat.add_le_add (codim_finsetInf_le cinto) (codim_finsetInf_le cout))
      _ = 2 * n * c := by rw [hub.card_sources, hub.card_targets]; ring
  · exact ⟨into u * out v, (hinto u hu).mul (hout v hv), fun ξ hξ =>
      mem_fix_mul (inf_le (f := fun u => fix (into u)) hu hξ.1) (inf_le (f := fun v => fix (out v)) hv hξ.2)⟩

end

/-! ## The induction -/

/-- **`c(h + 7) ≥ 2 c(h)`.** The equations of eight edges on `h + 7` lanes imply those of sixteen edges on `h` lanes. -/
theorem EdgesLose.double {h c : ℕ} (ih : EdgesLose F V h c) (hh : 2 ≤ h) : EdgesLose F V (h + 7) (2 * c) := by
  intro H _ C e₀ a u₀ v₀ hH he₀ huv ha
  obtain ⟨hub⟩ := Hub.nonempty (H := H) (by omega)
  obtain ⟨e, he, cheap⟩ := he₀.exists_all_edges huv ha
  obtain ⟨Z, atMost, detours⟩ := hub.exists_detours cheap
  have : 16 * c ≤ 2 * 4 * loss e₀ a := (EdgesLose.sixteen ih hH he detours).trans atMost
  omega

/-- **Proposition 5.1.** On `2 + 7 j` lanes, the loss of an edge is at least `2 ^ j`. -/
theorem edgesLose_two_pow : ∀ j : ℕ, EdgesLose F V (2 + 7 * j) (2 ^ j)
  | 0 => edgesLose_one _
  | j + 1 => by
    rw [pow_succ']
    exact EdgesLose.double (edgesLose_two_pow j) (Nat.le_add_right _ _)

/-- The loss of an edge is at most the dimension. -/
theorem EdgesLose.le_finrank [Finite H] {h c : ℕ} (lose : EdgesLose F V h c) (C : LinearCover F V H)
    (hh : h ≤ Nat.card H) (hH : 2 ≤ Nat.card H) : c ≤ finrank F V := by
  obtain ⟨u, v, huv⟩ := Finite.one_lt_card_iff_nontrivial.1 hH
  obtain ⟨x, hx⟩ := C.exists_lift (one_mem _)
  obtain ⟨a, ha⟩ := C.exists_lift (addEdge_mem huv)
  exact (lose C hh (hx.omega .one) huv ha).trans (codim_le_finrank _ _)

/-- **Theorem 3.6.** A linear cover for `h ≥ 2` lanes has dimension at least `2 ^ ⌊(h - 2) / 7⌋`. -/
theorem LinearCover.two_pow_le_finrank [Finite H] (C : LinearCover F V H) (hH : 2 ≤ Nat.card H) :
    2 ^ ((Nat.card H - 2) / 7) ≤ finrank F V :=
  EdgesLose.le_finrank (edgesLose_two_pow _) C (by omega) hH

end TwoWayAutomata
