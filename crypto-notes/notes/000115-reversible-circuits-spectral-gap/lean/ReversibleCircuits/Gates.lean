import ReversibleCircuits.Gap
import ReversibleCircuits.Adding
import Shared.Algebra.Groups.Alternating
import Shared.Algebra.Groups.Sign
/-!
# Groups of gates

Each random gate of the paper picks some wires and then a uniform element of a group of gates on them. This file names these
groups, shows that gates on disjoint wires commute and that gates are even, and rewrites each random gate in this form.
-/
noncomputable section
namespace ReversibleCircuits
open Equiv Function Subgroup

variable {n t : ℕ} {S T : Finset (Fin n)} {w w' : Triple n} {u : Fin n} {π : Perm (Str n)}

/-! ## What a gate does -/

/-- The set of the three wires. -/
def wires (w : Triple n) : Finset (Fin n) := Finset.univ.map w

theorem mem_wires : u ∈ wires w ↔ ∃ k, w k = u := by simp [wires]

theorem adjacent_val (i : Fin (n - 2)) (k : Fin 3) : (adjacent i k).val = i + k := rfl

theorem mem_wires_adjacent {i : Fin (n - 2)} : u ∈ wires (adjacent i) ↔ i.val ≤ u ∧ u ≤ i.val + 2 := by
  simp only [mem_wires, Fin.ext_iff, adjacent_val]
  exact ⟨fun ⟨k, h⟩ => by omega, fun h => ⟨⟨u - i, by omega⟩, by simp only; omega⟩⟩

/-- The triple of three given wires. -/
def triple {u j l : Fin n} (huj : u ≠ j) (hul : u ≠ l) (hjl : j ≠ l) : Triple n :=
  ⟨![u, j, l], fun a b => by fin_cases a <;> fin_cases b <;> simp [huj, hul, hjl, huj.symm, hul.symm, hjl.symm]⟩

theorem nonempty_triple (h : 3 ≤ n) : Nonempty (Triple n) := ⟨Fin.castLEEmb h⟩

@[simp] theorem gate_apply_wire (w : Triple n) (σ : Perm (Str 3)) (x : Str n) (k : Fin 3) : gate w σ x (w k) = σ (x ∘ w) k :=
  w.injective.extend_apply ..

theorem gate_apply_of_notMem (h : u ∉ wires w) (σ : Perm (Str 3)) (x : Str n) : gate w σ x u = x u :=
  extend_apply' _ _ _ (mem_wires.not.1 h)

/-- A gate applies `σ` to its three wires, and leaves the others alone. -/
theorem gate_eq_iff {σ : Perm (Str 3)} {x y : Str n} : gate w σ x = y ↔ σ (x ∘ w) = y ∘ w ∧ ∀ u ∉ wires w, x u = y u := by
  refine ⟨?_, fun ⟨inside, outside⟩ => funext fun u => ?_⟩
  · rintro rfl
    exact ⟨funext fun k => (gate_apply_wire ..).symm, fun u hu => (gate_apply_of_notMem hu ..).symm⟩
  by_cases hu : u ∈ wires w
  · obtain ⟨k, rfl⟩ := mem_wires.1 hu
    simp [inside]
  · rw [gate_apply_of_notMem hu, outside u hu]

theorem gate_comp (w : Triple n) (σ : Perm (Str 3)) (x : Str n) : gate w σ x ∘ w = σ (x ∘ w) := (gate_eq_iff.1 rfl).1.symm

/-- Placing a permutation on three wires is a homomorphism. -/
def gateHom (w : Triple n) : Perm (Str 3) →* Perm (Str n) :=
  .mk' (gate w) fun σ τ => Equiv.ext fun x =>
    gate_eq_iff.2 ⟨by simp [gate_comp], fun u hu => by simp [gate_apply_of_notMem hu]⟩

/-- The gates that apply an element of `G` to the wires `w`. -/
def gatesAt (G : Subgroup (Perm (Str 3))) (w : Triple n) : Subgroup (Perm (Str n)) := G.map (gateHom w)

/-! ## All the gates on a set of wires -/

/-- The permutations that neither change nor read any wire outside `S`. -/
def actingOn (S : Finset (Fin n)) : Subgroup (Perm (Str n)) where
  carrier := {π | (∀ x, ∀ u ∉ S, π x u = x u) ∧ ∀ x d, (∀ u ∈ S, d u = 0) → π (x + d) = π x + d}
  one_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  mul_mem' hπ hσ := ⟨fun x u hu => (hπ.1 _ u hu).trans (hσ.1 x u hu), fun x d hd => by simp [hσ.2 _ d hd, hπ.2 _ d hd]⟩
  inv_mem' {π} h := ⟨fun x u hu => by simpa using (h.1 (π⁻¹ x) u hu).symm, fun x d hd => π.injective (by simp [h.2 _ d hd])⟩

theorem gatesAt_le_actingOn (G : Subgroup (Perm (Str 3))) (w : Triple n) : gatesAt G w ≤ actingOn (wires w) := by
  rintro _ ⟨σ, -, rfl⟩
  refine ⟨fun x u hu => gate_apply_of_notMem hu σ x, fun x d hd => ?_⟩
  have unseen (y : Str n) : (y + d) ∘ w = y ∘ w := funext fun k => by simp [hd _ (mem_wires.2 ⟨k, rfl⟩)]
  change gate w σ (x + d) = gate w σ x + d
  exact gate_eq_iff.2 ⟨by rw [unseen, unseen, gate_comp], fun u hu => by simp [gate_apply_of_notMem hu]⟩

/-- The gates on three wires are all the permutations that involve no other wire. -/
theorem range_gateHom (w : Triple n) : (gateHom w).range = actingOn (wires w) := by
  refine le_antisymm ((gateHom w).range_eq_map.trans_le (gatesAt_le_actingOn ⊤ w)) fun π ⟨keeps, ignores⟩ => ?_
  let σ (a : Str 3) : Str 3 := π (extend w a 0) ∘ w
  have inside (x : Str n) : σ (x ∘ w) = π x ∘ w := by
    have := ignores (extend w (x ∘ w) 0) (x - extend w (x ∘ w) 0) fun u hu => by
      obtain ⟨k, rfl⟩ := mem_wires.1 hu
      simp [w.injective.extend_apply]
    rw [add_sub_cancel] at this
    exact funext fun k => by simp [σ, this, w.injective.extend_apply]
  have onto : Surjective σ := fun a => ⟨π.symm (extend w a 0) ∘ w, by rw [inside, apply_symm_apply, extend_comp w.injective]⟩
  exact ⟨.ofBijective σ (Finite.surjective_iff_bijective.1 onto),
    Equiv.ext fun x => gate_eq_iff.2 ⟨inside x, fun u hu => (keeps x u hu).symm⟩⟩

theorem gatesAt_top (w : Triple n) : gatesAt ⊤ w = actingOn (wires w) := (gateHom w).range_eq_map.symm.trans (range_gateHom w)

/-- Permutations on disjoint wires commute. -/
theorem actingOn_commute (h : Disjoint S T) : actingOn S ≤ centralizer (actingOn T) := fun π hπ σ hσ => Equiv.ext fun x => by
  have one := hπ.2 x (σ x - x) fun u hu => sub_eq_zero.2 (hσ.1 x u (Finset.disjoint_left.1 h hu))
  have two := hσ.2 x (π x - x) fun u hu => sub_eq_zero.2 (hπ.1 x u (Finset.disjoint_right.1 h hu))
  rw [add_sub_cancel] at one two
  rw [Perm.mul_apply, Perm.mul_apply, one, two]
  abel

/-- A gate that leaves a wire unused is an even permutation. -/
theorem actingOn_le_alternatingGroup (h : 4 ≤ n) (w : Triple n) : actingOn (wires w) ≤ alternatingGroup (Str n) := by
  rw [← range_gateHom]
  rintro _ ⟨σ, rfl⟩
  let Rest := {u // u ∉ wires w} → ZMod 2
  have card : Fintype.card Rest = 2 ^ (n - 3) := by
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]
    simp [wires]
  let split (x : Str n) : Str 3 × Rest := (x ∘ w, fun u => x u)
  have bijective : Bijective split := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, ?_⟩
    · exact (gate_eq_iff (w := w) (σ := 1) |>.2 ⟨rfl, fun _ _ => rfl⟩).symm.trans
        (gate_eq_iff.2 ⟨congrArg Prod.fst e, fun u hu => congrFun (congrArg Prod.snd e) ⟨u, hu⟩⟩)
    · simp only [Fintype.card_prod, card, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add]
      congr 1; omega
  exact (Perm.sign_eq_sign_of_equiv (gate w σ) (σ.prodCongr (.refl Rest)) (.ofBijective split bijective) fun x =>
    Prod.ext (gate_comp w σ x) (funext fun u => gate_apply_of_notMem u.2 σ x)).trans
      (Perm.sign_prodCongr_refl σ (card ▸ (Nat.even_pow.2 ⟨even_two, by omega⟩)))

/-! ## Relabelling the wires -/

/-- Move the bit on each wire `u` to the wire `τ u`. -/
def relabel : Perm (Fin n) →* Perm (Str n) := .mk' (fun τ => τ.arrowCongr (.refl _)) fun _ _ => rfl

@[simp] theorem relabel_apply (τ : Perm (Fin n)) (x : Str n) : relabel τ x = x ∘ τ.symm := rfl

theorem conj_relabel_apply (τ : Perm (Fin n)) (π : Perm (Str n)) (x : Str n) :
    (relabel τ * π * (relabel τ)⁻¹) x = π (x ∘ τ) ∘ τ.symm := rfl

theorem conj_mem_gatesAt {G : Subgroup (Perm (Str 3))} (τ : Perm (Fin n)) :
    ∀ π ∈ gatesAt G w, relabel τ * π * (relabel τ)⁻¹ ∈ gatesAt G (τ • w) := by
  rintro _ ⟨σ, hσ, rfl⟩
  refine ⟨σ, hσ, Equiv.ext fun x => gate_eq_iff.2 ⟨funext fun k => ?_, fun u hu => ?_⟩⟩
  · change _ = gate w σ (x ∘ τ) (τ.symm (τ (w k)))
    rw [symm_apply_apply, gate_apply_wire]
    rfl
  · change _ = gate w σ (x ∘ τ) (τ.symm u)
    rw [gate_apply_of_notMem fun h => hu (mem_wires.2 ((mem_wires.1 h).imp fun _ => τ.eq_symm_apply.1))]
    simp

theorem conj_mem_actingOn {τ : Perm (Fin n)} (h : ∀ u ∈ S, τ u ∈ T) :
    ∀ π ∈ actingOn S, relabel τ * π * (relabel τ)⁻¹ ∈ actingOn T := fun π hπ =>
  ⟨fun x u hu => (hπ.1 (x ∘ τ) (τ.symm u) fun mem => hu (by simpa using h _ mem)).trans (by simp),
    fun x d hd => funext fun u => (congrFun (hπ.2 (x ∘ τ) (d ∘ τ) fun u hu => hd _ (h u hu)) (τ.symm u)).trans
      (congrArg (_ + d ·) (τ.apply_symm_apply u))⟩

/-- A SWAP gate. -/
theorem relabel_swap_mem {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) : relabel (Equiv.swap a b) ∈ actingOn S := by
  refine ⟨fun x u hu => ?_, fun x d hd => funext fun u => ?_⟩ <;>
    simp only [relabel_apply, symm_swap, comp_apply, Pi.add_apply, swap_apply_def] <;> grind

/-! ## Controlled flips -/

/-- Controlled flips compose by adding their functions. -/
def controlledFlipHom : Multiplicative (ZMod 2 → ZMod 2 → ZMod 2) →* Perm (Str 3) :=
  .mk' (fun g => controlledFlip g.toAdd) fun g g' => Equiv.ext fun x => by
    simp [controlledFlip, add_assoc, add_comm (g.toAdd _ _)]

/-- The sixteen controlled flips. The paper's group `Γ(u; j, l)` is `gatesAt controlledFlips w`, for `w = (u, j, l)`. -/
def controlledFlips : Subgroup (Perm (Str 3)) := controlledFlipHom.range

theorem gate_controlledFlip (w : Triple n) (g : ZMod 2 → ZMod 2 → ZMod 2) (x : Str n) :
    gate w (controlledFlip g) x = x + Pi.single (w 0) (g (x (w 1)) (x (w 2))) :=
  gate_eq_iff.2 ⟨funext fun k => by by_cases h : k = 0 <;> simp [controlledFlip, h],
    fun u hu => by simp [show u ≠ w 0 from fun e => hu (mem_wires.2 ⟨0, e.symm⟩)]⟩

theorem canAdd_gatesAt {G : Subgroup (Perm (Str 3))} {g : ZMod 2 → ZMod 2 → ZMod 2} (h : controlledFlip g ∈ G) (w : Triple n) :
    CanAdd (gatesAt G w) (w 0) fun x => g (x (w 1)) (x (w 2)) :=
  ⟨_, ⟨_, h, rfl⟩, gate_controlledFlip w g⟩

theorem exists_of_mem_controlledFlips (h : π ∈ gatesAt controlledFlips w) :
    ∃ g : ZMod 2 → ZMod 2 → ZMod 2, ∀ x, π x = x + Pi.single (w 0) (g (x (w 1)) (x (w 2))) := by
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := h
  exact ⟨g.toAdd, gate_controlledFlip w _⟩

/-- Controlled flips commute if their targets lie in a set of wires and their controls outside it. -/
theorem controlledFlips_commute (h : w 0 ∈ S ∧ w 1 ∉ S ∧ w 2 ∉ S) (h' : w' 0 ∈ S ∧ w' 1 ∉ S ∧ w' 2 ∉ S) :
    gatesAt controlledFlips w ≤ centralizer (gatesAt controlledFlips w') := fun π hπ σ hσ => Equiv.ext fun x => by
  obtain ⟨g, hg⟩ := exists_of_mem_controlledFlips hπ
  obtain ⟨g', hg'⟩ := exists_of_mem_controlledFlips hσ
  have : w 1 ≠ w' 0 ∧ w 2 ≠ w' 0 ∧ w' 1 ≠ w 0 ∧ w' 2 ≠ w 0 := by grind
  simp [hg, hg', this, add_right_comm x]

/-! ## Affine gates -/

/-- The affine permutations of three bits. -/
def affineGates : Subgroup (Perm (Str 3)) := MonoidHom.range (G := Str 3 ≃ᵃ[ZMod 2] Str 3) (.mk' (·.toEquiv) fun _ _ => rfl)

/-- A permutation is affine just if it is a linear map followed by a translation. -/
theorem isAffine_iff {σ : Perm (Str 3)} : IsAffine σ ↔ ∃ (A : Str 3 →ₗ[ZMod 2] Str 3) (b : Str 3), ∀ x, σ x = A x + b := by
  refine ⟨?_, fun ⟨A, b, h⟩ => ?_⟩
  · rintro ⟨A, rfl⟩
    exact ⟨_, _, congrFun A.toAffineMap.decomp⟩
  · let B : Str 3 →ᵃ[ZMod 2] Str 3 := ⟨σ, A, by simp [h, add_assoc]⟩
    exact ⟨.ofBijective (φ := B) σ.bijective, Equiv.ext fun _ => rfl⟩

/-! ## The random gates as walks by groups -/

theorem oneOf_eq {ι : Type} [Finite ι] [h : Nonempty ι] (μ : ι → RandomPerm n) : oneOf μ = (unif ι).bind μ := dite_eq_left h

/-- A random gate is uniform among the permutations that involve only its three wires. So the order of these wires does not
matter. -/
theorem randomGateAt_eq (w : Triple n) : randomGateAt w = uniformIn (actingOn (wires w)) :=
  range_gateHom w ▸ law_hom (gateHom w)

theorem allToAll_eq [Nonempty (Triple n)] : allToAll n = groupWalk (unif (Triple n)) fun w => actingOn (wires w) :=
  (oneOf_eq _).trans (Law.bind_congr _ randomGateAt_eq)

theorem nearestNeighbour_eq [Nonempty (Fin (n - 2))] :
    nearestNeighbour n = groupWalk (unif (Fin (n - 2))) fun i => actingOn (wires (adjacent i)) :=
  (oneOf_eq _).trans (Law.bind_congr _ fun _ => randomGateAt_eq _)

theorem widthTwo_eq [Nonempty (Triple n)] : widthTwo n = groupWalk (unif (Triple n)) (gatesAt controlledFlips) :=
  (oneOf_eq _).trans (Law.bind_congr _ fun w =>
    (law_hom ((gateHom w).comp controlledFlipHom)).trans (congrArg _ (MonoidHom.range_comp ..)))

theorem mostlyAffine_eq [Nonempty (Triple n)] (p : ℝ) :
    mostlyAffine n p = groupWalk ((coin p).prod (unif (Triple n))) fun c => gatesAt (if c.1 then ⊤ else affineGates) c.2 := by
  rw [groupWalk, Law.prod, Law.bind_bind]
  refine Law.bind_congr _ fun general => ?_
  rw [Law.map_bind]
  cases general
  · have : Nonempty {σ // IsAffine σ} := ⟨(1 : affineGates)⟩
    refine (oneOf_eq _).trans (Law.bind_congr (unif _) fun w => ?_)
    rw [unif_cond_eq_law]
    exact (law_hom ((gateHom w).comp affineGates.subtype)).trans (by rw [MonoidHom.range_comp, range_subtype]; rfl)
  · exact (oneOf_eq _).trans (Law.bind_congr (unif _) fun w => by simp [randomGateAt_eq, gatesAt_top])

/-! ## Brickwork as one sequence of gates -/

theorem inSequence_append (L L' : List (RandomPerm n)) : inSequence (L ++ L') = inSequence (inSequence L :: L') := by
  induction L with
  | nil => rfl
  | cons μ L ih => simp only [List.cons_append, inSequence, ih]; rfl

/-- The order in which brickwork applies its gates. It has each of them exactly once. -/
def brickOrder (n : ℕ) : List (Fin (n - 2)) := [0, 1, 2].flatMap fun k => (List.finRange (n - 2)).filter (·.val % 3 = k)

theorem mem_brickOrder (l : Fin (n - 2)) : l ∈ brickOrder n := by
  simp [brickOrder]
  omega

theorem nodup_brickOrder (n : ℕ) : (brickOrder n).Nodup := by
  simp [brickOrder, List.nodup_append, (List.nodup_finRange _).filter]
  grind

theorem brickwork_eq (n : ℕ) : brickwork n = inSequence ((brickOrder n).map fun l => randomGateAt (adjacent l)) := by
  simp only [brickOrder, List.flatMap_cons, List.map_append, inSequence_append, inSequence]
  rfl

end ReversibleCircuits
