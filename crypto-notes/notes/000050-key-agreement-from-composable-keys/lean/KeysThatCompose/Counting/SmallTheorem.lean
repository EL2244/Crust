import KeysThatCompose.Counting.Subgroups
import Shared.Algebra.Groups.Actions
import Shared.Algebra.Groups.Sign

/-!
# The small theorem, by divisibility (Section 3.1)

> If `n - 3` of the marks are perfectly hidden by a key, then some mark is hidden even without one.

A combination of marks and a key is a *symmetry* if it leaves Bob's tuple unchanged. We count the keys of the symmetries
that mark nothing from coordinate `i` on, and let `i` grow. The count triples at each hidden mark that changes its
block. But `3 ^ (n - 3)` does not divide `(n - 3)!`.

The parties cannot run this proof, since their logic has no way to speak of the number of symmetries, and nothing else
depends on this file. It shows what the derivation in the other files proves at greater length.
-/

noncomputable section
namespace KeysThatCompose.Counting
open Derivations Equiv Finset MulAction

variable {n : ℕ} {X : Type} [MulAction (Key n) X] (w : Tuple n X)

/-- Under random marks before `i` and a random key, the tuple has the same distribution with and without mark `i`. -/
def PerfectlyHidden (i : Coordinate n) : Prop :=
  (uniformIn (hiders i)).map (· • mark i • w) = (uniformIn (hiders i)).map (· • w)

/-- The keys of the symmetries that mark nothing from coordinate `i` on. -/
def symmetryKeys (i : ℕ) : Subgroup (Key n) where
  carrier := {d | d ∈ fixing ∅ ∧ ∃ t, (∀ k : Coordinate n, i ≤ k → t k = 0) ∧ marked t d • w = w}
  one_mem' := ⟨one_mem _, 0, fun _ _ => rfl, marked_zero (n := n) 1 ▸ one_smul _ w⟩
  mul_mem' := by
    rintro d d' ⟨hd, t, ht, same⟩ ⟨hd', t', ht', same'⟩
    refine ⟨mul_mem hd hd', t + t', fun k hk => by simp [ht k hk, ht' k hk], ?_⟩
    rw [← marked_mul hd', mul_smul, same', same]
  inv_mem' := by
    rintro d ⟨hd, t, ht, same⟩
    exact ⟨inv_mem hd, -t, fun k hk => by simp [ht k hk], by rw [← marked_inv hd, inv_smul_eq_iff, same]⟩

variable {w} {i : Coordinate n}

/-- A mark is perfectly hidden exactly if some symmetry marks that coordinate once, and marks nothing after it. -/
theorem perfectlyHidden_iff : PerfectlyHidden w i ↔ ∃ g ∈ hiders i, g • mark i • w = w := by
  refine ⟨fun hidden => ?_, fun ⟨g, hg, same⟩ => ?_⟩
  · have outcome : w ∈ ((uniformIn (hiders i)).map (· • w)).support :=
      Law.mem_support_map.2 ⟨1, mem_support_uniformIn.2 (one_mem _), one_smul ..⟩
    rw [← hidden] at outcome
    simpa only [Law.mem_support_map, mem_support_uniformIn] using outcome
  · exact ((isMask_uniformIn _).remask ⟨g, mem_support_uniformIn.2 hg, same.symm⟩).symm

theorem symmetryKeys_mono {i j : ℕ} (le : i ≤ j) : symmetryKeys w i ≤ symmetryKeys w j :=
  fun _ ⟨hd, t, ht, same⟩ => ⟨hd, t, fun k hk => ht k (le.trans hk), same⟩

/-! ## The count triples at each hidden mark -/

/-- On each block, the key of a symmetry undoes its marks. -/
theorem inv_smul_of_symmetry {t : Coordinate n → ZMod 3} {d : Key n} (same : marked t d • w = w) (i : Coordinate n) :
    d⁻¹ • w i = cycle n ^ (t i).val • w i :=
  inv_smul_eq_iff.2 ((congrFun same i).symm.trans (mul_smul ..))

/-- A block that a mark changes has three different marked forms. -/
theorem marks_injective {y : X} (changes : cycle n • y ≠ y) :
    Function.Injective fun s : ZMod 3 => cycle n ^ s.val • y := by
  have three : cycle n • cycle n • cycle n • y = y := by
    simpa [pow_succ, mul_smul] using congrArg (· • y) (cycle_pow_three (n := n))
  have twice : cycle n • cycle n • y ≠ y := fun same => changes (by rwa [same] at three)
  intro s s' same
  refine ZMod.val_injective 3 ?_
  have := s.val_lt
  have := s'.val_lt
  dsimp only at same
  interval_cases s.val <;> interval_cases s'.val <;> simp_all [pow_succ, mul_smul, eq_comm (a := y)]

/-- The keys of the symmetries that may mark `i` take its block to all three of these forms. -/
theorem PerfectlyHidden.orbit_eq (hidden : PerfectlyHidden w i) :
    orbit (symmetryKeys w (i + 1)) (w i) = Set.range fun s : ZMod 3 => cycle n ^ s.val • w i := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨d, rfl⟩
    obtain ⟨-, t, -, same⟩ := inv_mem d.2
    exact ⟨t i, (inv_smul_of_symmetry same i).symm⟩
  · obtain ⟨_, ⟨t, d, ht, hd, rfl⟩, same⟩ := perfectlyHidden_iff.1 hidden
    rw [mark_eq_marked, smul_smul, marked_mul (one_mem (fixing ∅)), mul_one] at same
    have mem : d ∈ symmetryKeys w (i + 1) :=
      ⟨hd, _, fun k hk => by simp [ht k (by omega), show k ≠ i from Fin.ne_of_val_ne (by omega)], same⟩
    have once : d⁻¹ • w i = cycle n • w i := by
      simpa [ht i le_rfl, show (1 : ZMod 3).val = 1 from rfl] using inv_smul_of_symmetry same i
    have often (m : ℕ) : d⁻¹ ^ m • w i = cycle n ^ m • w i := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ, mul_smul, once, smul_smul, ((commute_cycle (inv_mem hd)).pow_left m).eq, mul_smul, ih, pow_succ',
          mul_smul]
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨_, pow_mem (inv_mem mem) s.val⟩, often s.val⟩

/-- Those that leave the block as it is do not mark it. -/
theorem mem_symmetryKeys_iff (changes : cycle n • w i ≠ w i) {d : Key n} :
    d ∈ symmetryKeys w i ↔ d ∈ symmetryKeys w (i + 1) ∧ d • w i = w i := by
  refine ⟨fun mem => ⟨symmetryKeys_mono i.val.le_succ mem, ?_⟩, fun ⟨⟨hd, t, ht, same⟩, fixed⟩ => ⟨hd, t, ?_, same⟩⟩
  · obtain ⟨-, t, ht, same⟩ := mem
    simpa [marked, ht i le_rfl] using congrFun same i
  · have unmarked : t i = 0 := marks_injective changes <| by
      simpa [inv_smul_eq_iff.2 fixed.symm] using (inv_smul_of_symmetry same i).symm
    exact fun k hk => hk.eq_or_lt.elim (fun eq => Fin.ext eq ▸ unmarked) (ht k)

theorem PerfectlyHidden.card_symmetryKeys (hidden : PerfectlyHidden w i) (changes : cycle n • w i ≠ w i) :
    Nat.card (symmetryKeys w (i + 1)) = 3 * Nat.card (symmetryKeys w i) := by
  rw [← ncard_orbit_mul_card_stabilizer (G := symmetryKeys w (i + 1)) (w i), hidden.orbit_eq,
    Set.ncard_range_of_injective (marks_injective changes), Nat.card_zmod]
  exact congrArg _ <| Nat.card_congr
    { toFun d := ⟨d.1.1, (mem_symmetryKeys_iff changes).2 ⟨d.1.2, d.2⟩⟩
      invFun d := ⟨⟨d.1, ((mem_symmetryKeys_iff changes).1 d.2).1⟩, ((mem_symmetryKeys_iff changes).1 d.2).2⟩ }

theorem three_pow_dvd_card {S : Finset (Coordinate n)} (hidden : ∀ k ∈ S, PerfectlyHidden w k ∧ cycle n • w k ≠ w k)
    {j : ℕ} (before : ∀ k ∈ S, k.val < j) : 3 ^ #S ∣ Nat.card (symmetryKeys w j) := by
  induction S using Finset.induction_on_max generalizing j with
  | empty => exact one_dvd _
  | insert i S last ih =>
    rw [forall_mem_insert] at hidden before
    refine dvd_trans ?_ (Subgroup.card_dvd_of_le (symmetryKeys_mono before.1))
    rw [hidden.1.1.card_symmetryKeys hidden.1.2, card_insert_of_notMem fun mem => lt_irrefl _ (last i mem), pow_succ']
    exact mul_dvd_mul_left 3 (ih hidden.2 last)

/-! ## There are not enough keys -/

/-- The keys form a group of permutations of `n - 3` letters. -/
theorem card_dvd_factorial (j : ℕ) : Nat.card (symmetryKeys w j) ∣ (n - 3).factorial := by
  let extend : Perm {p : Fin n // 3 ≤ p.val} →* Key n := Perm.ofSubtype
  have le : symmetryKeys w j ≤ extend.range := fun d hd =>
    Perm.mem_range_ofSubtype_iff_forall.2 fun p moved => not_lt.1 fun early =>
      moved (mem_fixing.1 hd.1 p (.inl early))
  have letters : Fintype.card {p : Fin n // 3 ≤ p.val} ≤ Fintype.card (Fin (n - 3)) :=
    Fintype.card_le_of_injective (fun p => ⟨p.1 - 3, by omega⟩) fun p q same => by
      rw [Fin.mk.injEq] at same
      exact Subtype.ext (by omega)
  refine (Subgroup.card_dvd_of_le le).trans ((Subgroup.card_range_dvd extend).trans ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  exact Nat.factorial_dvd_factorial (letters.trans_eq (Fintype.card_fin _))

theorem not_three_pow_dvd_factorial {m : ℕ} (pos : 0 < m) : ¬3 ^ m ∣ m.factorial := by
  rw [padicValNat_dvd_iff_le m.factorial_ne_zero, not_le]
  exact padicValNat_factorial_lt_of_ne_zero 3 pos.ne'

/-- **The small theorem.** If `n - 3` marks are perfectly hidden by a key, then one of them is hidden even without a
key: it does not change the tuple. -/
theorem some_mark_is_hidden_without_a_key (large : 4 ≤ n) {S : Finset (Coordinate n)} (many : n - 3 ≤ #S)
    (hidden : ∀ i ∈ S, PerfectlyHidden w i) : ∃ i ∈ S, mark i • w = w := by
  by_contra visible
  have changes (i) (hi : i ∈ S) : cycle n • w i ≠ w i := fun same =>
    visible ⟨i, hi, funext fun k => by by_cases eq : k = i <;> simp [mark, eq, same]⟩
  refine not_three_pow_dvd_factorial (m := n - 3) (by omega) ?_
  calc 3 ^ (n - 3) ∣ 3 ^ #S := pow_dvd_pow 3 many
    _ ∣ Nat.card (symmetryKeys w (20 * n)) :=
      three_pow_dvd_card (fun i hi => ⟨hidden i hi, changes i hi⟩) fun k _ => k.2
    _ ∣ (n - 3).factorial := card_dvd_factorial _

end KeysThatCompose.Counting
