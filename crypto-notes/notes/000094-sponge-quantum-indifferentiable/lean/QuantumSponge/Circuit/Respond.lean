import QuantumSponge.Circuit.Answer

/-! # Step 3 as a circuit

Taking the record out is cheap, and so is putting it back. -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Finset Matrix Shared.Quantum Function IdealOracle
open scoped Kronecker
variable [Family] {n : Parameters → ℕ} [stage : Stage n]

theorem fits_remainder {p : Parameters} {μ : p.Records} (fits : p.scheme.Fits (n p) μ) (z : p.Point) (y : p.State) :
    p.scheme.Fits (p.t + 1) (remainder z y μ) :=
  fits_of_erased fits (stage.le p) (fun k blank => by by_cases eq : k = target z y μ <;> simp [remainder, eq, blank])
    (by unfold remainder; split_ifs; exacts [forget_subset _ _ _, Subset.refl _])

theorem room_of_fits {p : Parameters} {μ : p.Records} (fits : p.scheme.Fits (n p) μ) : #(tree μ.1) ≤ p.t + 3 ∧ #μ.2 + 2 ≤ p.t + 3 := by
  obtain ⟨-, _, _, -⟩ := tree_of_fits fits
  have := stage.le p
  omega

section
variable {p : Parameters} {z : p.Point} {y : p.State} {μ : p.Records} {k : Entry (p.r + p.c)} (db : (perm _).IsDatabase μ.2)
include db

/-- The entries that remain, ... -/
theorem mem_remainder : k ∈ (remainder z y μ).2 ↔
    k ∈ μ.2 ∧ ¬(p.scheme.edgeOf z y μ = none ∧ k = (perm _).entry z (((perm _).lookup z μ.2).getD 0)) := by
  by_cases h : p.scheme.edgeOf z y μ = none <;> simp only [remainder, h, ite_true, ite_false, true_and, false_and, not_false_iff, and_true]
  exact db.mem_forget.trans (and_congr_right fun hk => ⟨fun h => h _, fun h a eq => h (by rw [db.lookup_eq_some.2 (eq ▸ hk)]; exact eq)⟩)

/-- ... and how the number that was taken out restores the other one. -/
theorem mem_restored (z : p.Point) (y : p.State) : k ∈ μ.2 ↔ k ∈ (remainder z y μ).2 ∨
    (p.scheme.edgeOf z y μ = none ∧ ¬takenNumber z y μ = 0) ∧
      k = (perm _).entry z (answerOf z (remainder z y μ).2 (takenNumber z y μ)) := by
  by_cases h : p.scheme.edgeOf z y μ = none <;> simp only [remainder, takenNumber, h, ite_true, ite_false, true_and, false_and, or_false]
  rw [(entryNumber_spec _ db).2, db.mem_forget, entryNumber]
  refine ⟨fun hk => or_iff_not_imp_right.2 fun other => ⟨hk, fun a eq => other ?_⟩, fun h => h.elim (·.1) fun h => ?_⟩
  · rw [db.lookup_eq_some.2 (eq ▸ hk)]; exact ⟨Nat.succ_ne_zero _, eq⟩
  · cases found : (perm _).lookup z μ.2 <;> rw [found] at h
    exacts [(h.1 rfl).elim, h.2 ▸ entry_mem_of_lookup found]

end

variable {X α : Parameters → Type} [∀ p, Bits (α p)] {e : ∀ p, X p → α p}
  {μ : ∀ p : Parameters, X p → p.Records} {z : ∀ p : Parameters, X p → p.Point} {y : ∀ p : Parameters, X p → p.State}

theorem Cheap.slotNumber {s : ∀ p : Parameters, X p → Slot (p.r + p.c)} (h : Cheap e s) : Scalar e fun p x => slotNumber (s p x) :=
  h.fst.test.ite ((h.snd.scalar narrow_state).add (.numeral 1)) (.numeral 0)

/-- From the memory, the remainder and the record are cheap: the maps (ii) to (iv) of Appendix B. -/
theorem Knows.takeOut (K : Knows e μ) (fits : ∀ (p : Parameters) x, p.scheme.Fits (n p) (μ p x)) (hz : Cheap e z) (hy : Cheap e y) :
    (Knows e fun p x => remainder (z p x) (y p x) (μ p x)) ∧ Cheap e fun p x => taken (z p x) (y p x) (μ p x) := by
  obtain ⟨off, target, -⟩ := K.route hz hy
  have fits' (p x) := fits_remainder (fits p x) (z p x) (y p x)
  have room (p x) := room_of_fits (n := fun p => p.t + 1) (fits' p x)
  have point := hz.snd.scalar narrow_state
  have stored := K.entries.read hz.fst.test point
  have answer : Scalar e fun p x => num (((permutation p.State).lookup (z p x) (μ p x).2).getD 0) :=
    (stored.sub (.numeral 1)).congr fun p x _ => by
      beta_reduce; cases (permutation p.State).lookup (z p x) (μ p x).2; exacts [num_zero_word.symm, rfl]
  have entries : KnowsEntries e fun p x => (remainder (z p x) (y p x) (μ p x)).2 :=
    K.entries.write hz.fst.test point answer (fun p x k ne => ((mem_remainder (fits p x).1).trans (and_iff_left fun h => ne h.2)).symm)
      (fun p x => (fits' p x).1) (fun p x => (Nat.le_add_right _ _).trans (room p x).2)
      (((K.entries.has hz.fst.test point answer).and off.not).congr fun p x _ =>
        ((mem_remainder (fits p x).1).trans (and_congr_right' (not_congr (and_iff_left rfl)))).symm)
  have rank := (stored.eq (.numeral 0)).ite (.numeral 0) ((entries.freeBelow hz.fst.test answer).add (.numeral 1))
  have number : Scalar e fun p x => takenNumber (z p x) (y p x) (μ p x) :=
    (off.ite rank (K.cells.readLabel target)).congr fun p x _ => by
      by_cases h : p.scheme.edgeOf (z p x) (y p x) (μ p x) = none <;> simp only [takenNumber, remainder, entryNumber, h, ite_true, ite_false]
      cases (permutation p.State).lookup (z p x) (μ p x).2 <;> rfl
  refine ⟨⟨K.cells.write target (fun _ _ _ ne => (update_of_ne ne _ _).symm) (fun p x => ?_) (fun p x => (tree_of_fits (fits' p x)).1)
    (fun p x => (room p x).1) ((Held.numeral 0).congr fun _ _ _ => by simp only [remainder, update_self, num_zero_word])
    ((Held.numeral 0).congr fun _ _ _ => by simp only [remainder, update_self]; rfl), entries⟩,
    (K.cells.readHidden target).pair ((number.eq (.numeral 0)).not.bool.pair ((number.sub (.numeral 1)).word _))⟩
  rw [← target_remainder (fits p x)]
  exact live_parent_target _ _ _

/-- From the remainder and the record, the memory is cheap, because the remainder still decides where the record belongs. -/
theorem Knows.putBack (K : Knows e fun p x => remainder (z p x) (y p x) (μ p x)) (fits : ∀ (p : Parameters) x, p.scheme.Fits (n p) (μ p x))
    (hz : Cheap e z) (hy : Cheap e y) (record : Cheap e fun p x => taken (z p x) (y p x) (μ p x)) : Knows e μ := by
  obtain ⟨off, target, -⟩ := K.route hz hy
  simp only [edgeOf_remainder (fits _ _), target_remainder (fits _ _)] at off target
  have point := hz.snd.scalar narrow_state
  have number : Scalar e fun p x => takenNumber (z p x) (y p x) (μ p x) :=
    record.snd.slotNumber.congr fun p x _ => slotNumber_slotOf (takenNumber_le (fits p x))
  have previous := number.sub (.numeral 1)
  have answer : Scalar e fun p x => num (answerOf (z p x) (remainder (z p x) (y p x) (μ p x)).2 (takenNumber (z p x) (y p x) (μ p x))) :=
    (((number.eq (.numeral 0)).ite (.numeral 0) (K.entries.nthFree hz.fst.test previous)).word _).scalar narrow_state
  have mem (p x k) := mem_restored (k := k) (fits p x).1 (z p x) (y p x)
  refine ⟨K.cells.write target (fun _ _ _ ne => update_of_ne ne _ _) (fun _ _ => live_parent_target _ _ _)
      (fun p x => (tree_of_fits (fits p x)).1) (fun p x => (room_of_fits (fits p x)).1) (record.fst.scalar narrow_state)
      ((off.ite (.numeral 0) number).congr fun p x _ => ?_),
    K.entries.write hz.fst.test point answer (fun p x k ne => ((mem p x k).trans (or_iff_left fun h => ne h.2)).symm)
      (fun p x => (fits p x).1) (fun p x => (Nat.le_add_right _ _).trans (room_of_fits (fits p x)).2)
      (((K.entries.has hz.fst.test point answer).or (off.and (number.eq (.numeral 0)).not)).congr fun p x _ =>
        ((mem p x _).trans (or_congr_right (and_iff_left rfl))).symm)⟩
  beta_reduce
  split_ifs with h
  · rw [Circuit.target, h, Option.elim_none, (tree_of_fits (fits p x)).2.2.2]; rfl
  · exact ite_eq_right h

/-- The reading of the record, with the remainder as its control. -/
theorem local_answerOp : Local Family.size (registerCode n) fun p H (x : Registers n p) => answerOp H x.point x.work x.memory := by
  obtain ⟨point, -, work, K⟩ := sees_all n
  obtain ⟨off, target, -⟩ := K.route point work
  have spelled := K.spell (n := n) (fun _ x => x.fits) target
  have compress : Local 0 (registerCode n) fun p _ (x : Registers n p) =>
      compressSlot (p.r + p.c) (slotSize p (slotKind x.point x.work x.memory)) :=
    Local.compressSlot slotSize (fun _ => rfl)
      (fun | _, 0 => Nat.zero_le _ | _, 1 => Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _) | _, _ + 2 => Nat.sub_le _ _)
      (off.ite ((K.entries.listed false).card.add (.numeral 2)) (target.isRoot.ite (.numeral 0) (.numeral 1)))
      fun p x => by have := (room_of_fits x.fits).2; show _ ≤ p.t + 3; unfold slotKind; split_ifs <;> omega
  have unpack := (target.openHidden.onLeft.mul compress.onRight).congr fun _ _ _ =>
    (mul_kronecker_mul _ _ _ _).symm.trans (congrArg₂ _ (Matrix.mul_one _) (Matrix.one_mul _))
  refine Local.read (g := fun p (x : Registers n p) => ownAnswer x.point x.work x.memory) unpack spelled.addHash ?_
  have context := cheap_context (e := registerCode n) (L := fun p => p.State × Slot (p.r + p.c))
  have record := cheap_register (e := registerCode n) (L := fun p => p.State × Slot (p.r + p.c))
  have number := record.snd.slotNumber
  have previous := number.sub (.numeral 1)
  obtain ⟨point, -, work, K⟩ := context.sees _
  obtain ⟨off, target, offset⟩ := K.route point work
  exact off.choose narrow_state (((number.eq (.numeral 0)).ite (.numeral 0) (K.entries.nthFree point.fst.test previous)).word _)
    ((target.isRoot.choose narrow_state (.const fun p => p.iv)
      ((spelled.ownBits _ context record.fst).setInner (previous.word _))).add narrow_state.affordable offset)

/-- The remainder, and beside it the response and the record. -/
def apart (n : Parameters → ℕ) [Stage n] (p : Parameters) (x : Registers n p) :
    Registers (fun p => p.t + 1) p × p.State × p.State × Slot (p.r + p.c) :=
  ((((x.point, 0), x.work), ⟨remainder x.point x.work x.memory, fits_remainder x.fits _ _⟩), x.response, taken x.point x.work x.memory)

theorem cheap_apart : Interchangeable (registerCode n) fun p x => (registerCode (fun p => p.t + 1) p (apart n p x).1, (apart n p x).2) where
  there := by
    have all := sees_all n
    obtain ⟨rest, record⟩ := all.memory.takeOut (n := n) (fun _ x => x.fits) all.point all.work
    have kept : Sees (registerCode n) fun p x => (apart n p x).1 := ⟨all.point, .const fun _ => 0, all.work, rest⟩
    exact kept.code.pair (all.response.pair record)
  back := by
    have parts := Cheap.refl (e := fun p x => (registerCode (fun p => p.t + 1) p (apart n p x).1, (apart n p x).2))
    have kept := parts.fst.sees fun p x => (apart n p x).1
    have whole := Knows.putBack (n := n) (μ := fun p (x : Registers n p) => x.memory) (z := fun _ x => x.point) (y := fun _ x => x.work)
      kept.memory (fun _ x => x.fits) kept.point kept.work parts.snd.snd
    exact Sees.code (f := fun _ x => x) ⟨kept.point, parts.snd.fst, kept.work, whole⟩

/-- Step 3 is a circuit of quasi-linear size with one query to each hash function. -/
theorem fast_respond : Fast Family.size (registerCode fun p => p.t) (registerCode fun p => p.t + 1)
    fun p H T => T ᵥ* p.scheme.respondStep id H p.t := by
  refine (local_answerOp (n := fun p => p.t + 1)).fast.recoded (apart fun p => p.t) (apart fun p => p.t + 1) cheap_apart cheap_apart
    fun p H T ⟨⟨⟨z, a⟩, y⟩, μ⟩ => ?_
  obtain ⟨G, hG⟩ : ∃ G : p.Records → Ket (p.State × p.State × Slot (p.r + p.c)), ∀ ν l, T ((((z, 0), y), ν), l) = G ν.val l :=
    ⟨extend Subtype.val (fun ν l => T ((((z, 0), y), ν), l)) 0, fun ν l => by rw [Subtype.val_injective.extend_apply]⟩
  refine Eq.trans ?_ ((row_respond_eq (z := z) (y := y) H μ.2 G a).symm.trans (Eq.symm ?_))
  · simp only [apart, hG]
  · rw [vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm,
      sum_eq_single y (fun _ _ ne => by simp [Scheme.respondStep, ne]) (by simp), Fintype.sum_prod_type,
      sum_eq_single z (fun _ _ ne => by simp [Scheme.respondStep, ne]) (by simp)]
    simp only [apart, hG, Scheme.respondStep, of_apply, and_self, ite_true, Scheme.row]

end QuantumSponge.Circuit
