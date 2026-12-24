import EKEX.Run.Lengthening
import EKEX.Run.Answer

/-! # A round is told by its wide code

The wide code is uniform. The code that Bob received, and the vectors that he sends, can be read from it, and for that it is
enough to see the codewords that the added pairs keep. This is the paper's reduced view. -/

noncomputable section
namespace EKEX.Schedule
open Matrix Run
variable (S : Schedule) (r : ℕ) {p : ℕ} [Modulus p]

/-- The number of merged pairs that consist of added coordinates. -/
def addedPairs : ℕ := min (S.pairs r) ((S.added r - S.joined r - S.punctured r) / 2)

def addedPair : Fin (S.addedPairs r) × Bool ↪ S.Wide r :=
  ⟨Sum.inl ∘ Prod.map (Fin.castLE (min_le_left _ _)) id, Sum.inl_injective.comp ((Fin.castLE_injective _).prodMap Function.injective_id)⟩

def wideLaw (p : ℕ) [Modulus p] : Law (Code p (S.Wide r)) := codeLaw p _ (S.excess r + S.added r)

/-- A uniform wide code from which Alice would relay `C`. -/
def unrelay (C : Code p (S.Coord (r + 1))) : Law (Code p (S.Wide r)) := (unpuncture (S.punctured r) C).bind (unreduce (S.pairs r))

theorem mem_push_merge {Y : Code p (S.Wide r)} {c} : c ∈ push (S.merge r) Y ↔
    vec (Sum.elim (fun k => c (.inl (Fin.castAdd _ k))) (c ∘ Sum.inr)) (fun k => c (.inl (Fin.natAdd _ k))) 0 ∈ Y :=
  mem_push fun x => by
    have single (k) : S.merge r x (.inl (Fin.castAdd _ k)) = x (.inr (.inl k)) := by simp [merge]
    have pair (k) : S.merge r x (.inl (Fin.natAdd _ k)) = across x k := by simp [merge, across]
    rw [dotProduct_comm x, vec_dot, dotProduct_comm, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_add, add_assoc, add_left_comm]
    simp only [single, pair]
    exact congrArg₂ (· + ·) rfl (Fintype.sum_sum_type fun i => Sum.elim (fun k => c (.inl (Fin.castAdd _ k))) (c ∘ Sum.inr) i * x (.inr i)).symm

theorem restrict_push_merge (Y : Code p (S.Wide r)) : (push (S.merge r) Y).restrict Sum.inr = (reduce Y).restrict Sum.inr := by
  ext c
  simp only [LinearCode.mem_restrict, mem_push_merge, mem_reduce]
  constructor
  · rintro ⟨d, h, rfl⟩
    exact ⟨_, ⟨_, h⟩, rfl⟩
  · rintro ⟨u, ⟨a, h⟩, rfl⟩
    refine ⟨Sum.elim (Fin.append (u ∘ Sum.inl) a) (u ∘ Sum.inr), ?_, rfl⟩
    rw [← Sum.elim_comp_inl_inr u] at h
    simpa only [Sum.elim_inl, Fin.append_left, Fin.append_right, Sum.elim_comp_inr] using h

theorem push_merge_keptBy (Y : Code p (S.Wide r)) : push (S.merge r) (keptBy (S.addedPair r) Y) = push (S.merge r) Y := by
  ext c
  rw [mem_push_merge, mem_push_merge, mem_keptBy]
  exact and_iff_left fun k => congrFun across_vec _

/-- The `k`-th coordinate of the lengthened code, if the added ones come first and the marked ones are left out. -/
def slot (k : ℕ) (h : k < S.added r + S.n r) : Fin (S.added r) ⊕ S.Coord r :=
  if lt : k < S.added r then .inl ⟨k, lt⟩ else .inr (.inr ⟨k - S.added r, by omega⟩)

theorem unit_dot {k : ℕ} (h : k < S.n r) (z : S.Coord r → ZMod p) : S.unit r k ⬝ᵥ z = z (.inr ⟨k, h⟩) := by
  have (j : Fin (S.n r)) : j.1 = k ↔ j = ⟨k, h⟩ := (Fin.ext_iff (b := ⟨k, h⟩)).symm
  simp [unit, dotProduct, Fintype.sum_sum_type, this]

theorem temporary_dot {k : ℕ} (h : k < S.added r + S.n r) (b) (z : S.Coord r → ZMod p) :
    S.temporary r b k ⬝ᵥ z = extend b z (S.slot r k h) := by
  unfold temporary slot
  split_ifs
  exacts [rfl, S.unit_dot r _ z]

variable {S r} (steps : S.Steps r)

/-- The wide code is the lengthened code, with its coordinates in another order. -/
def Steps.place : S.Wide r → Fin (S.added r) ⊕ S.Coord r :=
  have count := steps.2.1
  have d : S.setAside r = S.n r - S.n (r + 1) := rfl
  have u : S.joined r = S.n (r + 1) - S.n r := rfl
  fun
    | .inl k => S.slot r (S.joined r + S.punctured r + 2 * k.1 + k.2.toNat) (by have := k.2.toNat_le; omega)
    | .inr (.inl k) => S.slot r (S.joined r + k) (by omega)
    | .inr (.inr (.inl i)) => .inr (.inl i)
    | .inr (.inr (.inr j)) => S.slot r (if j < S.joined r then j else j - S.joined r + S.setAside r + S.added r)
        (by split_ifs <;> omega)

theorem Steps.place_bijective : Function.Bijective steps.place := by
  have count := steps.2.1
  have inj {k k' h h'} : S.slot r k h = S.slot r k' h' ↔ k = k' := by unfold slot; split_ifs <;> simp <;> omega
  have ne {k h i} : S.slot r k h ≠ .inr (.inl i) := by unfold slot; split_ifs <;> simp
  have ne' {k h i} : .inr (.inl i) ≠ S.slot r k h := ne.symm
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp; unfold setAside joined at count; omega⟩
  rintro (⟨k, _ | _⟩ | k | i | j) (⟨k', _ | _⟩ | k' | i' | j') <;>
      simp only [Steps.place, inj, ne, ne', Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Bool.toNat_false, Bool.toNat_true,
        reduceCtorEq, and_true, and_false, imp_self] <;> (try split_ifs) <;> omega

def Steps.order : S.Wide r ≃ Fin (S.added r) ⊕ S.Coord r := .ofBijective _ steps.place_bijective

theorem Steps.push_widening (b) (C : Code p (S.Coord r)) :
    push (S.widening r b).mulVecLin C = (lengthen C b).restrict steps.order := by
  have entries : (S.widening r b).mulVecLin = LinearMap.funLeft _ _ steps.order ∘ₗ extend b := by
    refine LinearMap.ext fun z => funext ?_
    rintro (k | k | i | j)
    · exact S.temporary_dot r (by have := steps.2.1; have := k.2.toNat_le; unfold setAside at *; omega) b z
    · exact S.temporary_dot r (by have := steps.2.1; unfold setAside at *; omega) b z
    · exact (single_dotProduct z 1 (.inl i)).trans (one_mul _)
    · refine Eq.trans (congrArg (· ⬝ᵥ z) (?_ : S.keptEntry r b j = _)) (S.temporary_dot r
        (by have := steps.2.1; unfold setAside joined at *; split_ifs <;> omega) b z)
      unfold keptEntry
      split_ifs
      · rfl
      · simp [temporary]
  rw [entries, ← push_push]
  exact (dual_restrict steps.order _).trans (by rw [LinearCode.dual_dual]; rfl)

include steps in
theorem Steps.close_wide (sized : S.Sized r) : Close slip
    ((codeLaw p (S.Coord r) (S.excess r)).bind fun C => (randomFrame C (S.added r)).map fun b => push (S.widening r b).mulVecLin C)
    (S.wideLaw r p) := by
  have := (close_lengthen (p := p) (I := S.Coord r) (x := S.excess r) (e := S.added r) (h := S.hullDim r)
    (by simp only [Sized, hullDim, length, Fintype.card_sum, Fintype.card_fin] at sized ⊢; omega) sized.2.1
    (by unfold added; omega)).map fun L => L.restrict steps.order
  simpa only [codeLaw_restrict, Law.bind_map, Law.map_map, steps.push_widening, wideLaw] using this

include steps in
theorem Steps.close_unrelay (sized : S.Sized (r + 1)) :
    Close (slip + slip) ((codeLaw p _ (S.excess (r + 1))).bind (S.unrelay r)) (S.wideLaw r p) := by
  have e : S.added r = _ := rfl.trans (added.eq_1 S r)
  have c : S.punctured r = _ := rfl.trans (punctured.eq_1 S r)
  obtain ⟨rises, -, low, -⟩ := steps
  have large := sized.2.1
  have card : 2 * S.hullDim (r + 1) + (S.excess (r + 1)).natAbs = Fintype.card (S.Coord (r + 1)) := by
    simp only [Sized, hullDim, length, Fintype.card_sum, Fintype.card_fin] at sized ⊢; omega
  rw [show S.excess (r + 1) = S.excess r + S.added r + S.punctured r by omega]
  exact ((close_unpuncture (by omega) large (by omega)).bind_left (unreduce _)).trans
    (close_unreduce_code (h := S.hullDim (r + 1) + S.punctured r) (by rw [Fintype.card_sum, Fintype.card_fin]; omega) (by omega) (by omega))

/-- All that is shown of a round, from the two openings and the wide code before and after Bob's mask. -/
def Steps.tell (z : S.Coord r → ZMod p) (y : S.Coord (r + 1) → ZMod p) (Y Y' : Code p (S.Wide r)) :
    S.Opened r p × S.Reply r p × (S.Coord (r + 1) → ZMod p) :=
  let L := (keptBy (S.addedPair r) Y).restrict steps.order.symm
  ((shorten L, z), S.replyOf r (fun i j => echelon L (.inl i) (.inr j)) z y Y', y)

theorem Steps.tell_keptBy (z y) (Y Y' : Code p (S.Wide r)) :
    steps.tell z y (keptBy (S.addedPair r) Y) (keptBy (S.addedPair r) Y') = steps.tell z y Y Y' := by
  have : keptBy (S.addedPair r) (keptBy (S.addedPair r) Y) = keptBy (S.addedPair r) Y := inf_right_idem ..
  simp only [Steps.tell, this, replyOf, push_merge_keptBy]

theorem Steps.tell_widening {C : Code p (S.Coord r)} {b} (frame : b ∈ (randomFrame C (S.added r)).support) (z y Y') :
    steps.tell z y (push (S.widening r b).mulVecLin C) Y' = ((C, z), S.replyOf r b z y Y', y) := by
  rw [Steps.tell, steps.push_widening]
  set L := (keptBy (S.addedPair r) ((lengthen C b).restrict steps.order)).restrict steps.order.symm with hL
  have mem (α : ℕ → ZMod p) (c) (paired : ∀ k, S.joined r + S.punctured r + 2 * k + 1 < S.added r →
      α (S.joined r + S.punctured r + 2 * k) + ι * α (S.joined r + S.punctured r + 2 * k + 1) = 0) :
      Sum.elim (fun i : Fin _ => α i) c ∈ L ↔ c - ∑ i : Fin _, α i • b i ∈ C := by
    simp only [hL, mem_restrict_equiv, mem_keptBy, Equiv.symm_symm, Equiv.apply_symm_apply]
    refine (and_iff_left fun k => ?_).trans mem_lengthen
    have lt : S.joined r + S.punctured r + 2 * k + 1 < S.added r := by have := k.2; unfold addedPairs at this; omega
    rw [show steps.order (S.addedPair r (k, false)) = _ from dite_eq_left (Nat.lt_of_succ_lt lt),
      show steps.order (S.addedPair r (k, true)) = _ from dite_eq_left lt]
    exact paired k lt
  have short (c) : Sum.elim (0 : Fin (S.added r) → ZMod p) c ∈ L ↔ c ∈ C := (mem 0 c (by simp)).trans (by simp)
  set b' : Fin (S.added r) → S.Coord r → ZMod p := fun i j => echelon L (.inl i) (.inr j)
  have sums (α : ℕ → ZMod p) (paired) : ∑ i : Fin _, α i • b' i = ∑ i : Fin _, α i • b i :=
    (Matrix.vecMul_eq_sum _ (of b')).symm.trans <| echelon_extends ((mem α _ paired).2 (by simp)) fun c j hc leads => by
      simp [Finset.sum_apply, frame_reduced frame _ j (echelon_pivot_iff.2 ⟨c, (short c).1 hc, leads⟩)]
  have linear (b : Fin _ → S.Coord r → ZMod p) (k) :
      S.temporary r b k = S.temporary r 0 k - ∑ i : Fin _, (if i.1 = k then 1 else 0 : ZMod p) • b i := by
    unfold temporary
    split_ifs with h
    · have (j : Fin (S.added r)) : j.1 = k ↔ j = ⟨k, h⟩ := (Fin.ext_iff (b := ⟨k, h⟩)).symm
      simp [this]
    · have (j : Fin (S.added r)) : j.1 ≠ k := by omega
      simp [this]
  have single {k} (h : k < S.joined r + S.punctured r) : S.temporary r b' k = S.temporary r b k := by
    rw [linear b', linear b, sums (fun i => if i = k then 1 else 0) fun _ _ => by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp]
  have deleted : S.deletedEntry r b' = S.deletedEntry r b := funext fun k => by
    unfold deletedEntry
    split_ifs with h
    · exact single (by omega)
    have := sums (fun i => (if i = S.joined r + S.punctured r + 2 * (k - S.punctured r) then 1 else 0) +
      ι * if i = S.joined r + S.punctured r + 2 * (k - S.punctured r) + 1 then 1 else 0) fun _ _ => by
        split_ifs <;> first | omega | simp [Modulus.ι_mul_ι]
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum] at this
    simp only [linear b', linear b, smul_sub, sub_add_sub_comm, this]
  have joined (k : Fin (S.joined r)) := single (k := k) (by omega)
  have entry (j : Fin (S.n (r + 1))) : (if j < S.joined r then S.temporary r b' j ⬝ᵥ z - 1 else 0) =
      if j < S.joined r then S.temporary r b j ⬝ᵥ z - 1 else 0 := ite_congr rfl (fun h => by rw [single (by omega)]) fun _ => rfl
  simp only [replyOf, deleted, joined, entry, show shorten L = C from Submodule.ext fun c => mem_shorten.trans (short c)]

end EKEX.Schedule
