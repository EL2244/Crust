import KeysThatCompose.Derivations.Lines
import KeysThatCompose.Marks

/-!
# The subgroups of marks and keys (Section 9.1)

The paper's `Tᵢ Dⱼ` consists of marks on the first `i` coordinates, followed by one key for the whole tuple that fixes
the first `j` letters. Such keys commute with marks, so this is a direct product. We also show how to recognize its
elements and how to draw one at random.
-/

noncomputable section
namespace KeysThatCompose.Counting
open Derivations Equiv Finset

variable {n i i' : ℕ} {A A' : Finset (Fin n)} {t t' : Coordinate n → ZMod 3} {d d' : Key n}

/-! ## Marks followed by a key -/

/-- The keys that fix the first three letters and the letters in `A`. -/
def fixing (A : Finset (Fin n)) : Subgroup (Key n) := fixingSubgroup (Key n) {p : Fin n | p.val < 3 ∨ p ∈ A}

theorem mem_fixing : d ∈ fixing A ↔ ∀ p : Fin n, p.val < 3 ∨ p ∈ A → d p = p := mem_fixingSubgroup_iff _

theorem fixing_antitone : Antitone (fixing (n := n)) := fun _ _ le =>
  fixingSubgroup_antitone _ _ fun _ hp => Or.imp_right (le ·) hp

/-- Mark each coordinate `k` exactly `t k` times, and then encrypt the whole tuple under `d`. -/
def marked (t : Coordinate n → ZMod 3) (d : Key n) : Tuple n (Key n) := fun k => d * cycle n ^ (t k).val

theorem cycle_pow_three : cycle n ^ 3 = 1 := by
  unfold cycle
  split_ifs
  · ext p
    simp only [pow_succ, pow_zero, Perm.mul_apply, Perm.one_apply, Perm.threeCycle, swap_apply_def]
    grind
  · exact one_pow 3

theorem commute_cycle (hd : d ∈ fixing A) : Commute d (cycle n) := by
  have fixes := mem_fixing.1 hd
  unfold cycle
  split_ifs
  · refine mul_inv_eq_iff_eq_mul.1 ?_
    rw [Perm.conj_threeCycle, fixes _ (.inl (by simp)), fixes _ (.inl (by simp)), fixes _ (.inl (by simp))]
  · exact .one_right d

theorem marked_zero (d : Key n) : marked 0 d = fun _ => d := funext fun _ => mul_one d

theorem mark_eq_marked (i : Coordinate n) : mark i = marked (Pi.single i 1) 1 := by
  funext k
  by_cases h : k = i <;> simp [mark, marked, h, show (1 : ZMod 3).val = 1 from rfl]

theorem marked_mul (hd : d' ∈ fixing A) : marked t d * marked t' d' = marked (t + t') (d * d') := by
  funext k
  simp only [Pi.mul_apply, Pi.add_apply, marked, ZMod.val_add, ← pow_eq_pow_mod _ cycle_pow_three, pow_add, mul_assoc,
    ((commute_cycle hd).pow_right _).left_comm]

theorem marked_inv (hd : d ∈ fixing A) : (marked t d)⁻¹ = marked (-t) d⁻¹ :=
  inv_eq_of_mul_eq_one_left (by rw [marked_mul hd, neg_add_cancel, inv_mul_cancel, marked_zero]; rfl)

/-! ## The subgroups -/

/-- Marks on the coordinates below `i`, followed by a key that fixes the first three letters and those in `A`. -/
def markGroup (i : ℕ) (A : Finset (Fin n)) : Subgroup (Tuple n (Key n)) where
  carrier := {g | ∃ t d, (∀ k : Coordinate n, i ≤ k → t k = 0) ∧ d ∈ fixing A ∧ marked t d = g}
  one_mem' := ⟨0, 1, fun _ _ => rfl, one_mem _, marked_zero 1⟩
  mul_mem' := by
    rintro _ _ ⟨t, d, ht, hd, rfl⟩ ⟨t', d', ht', hd', rfl⟩
    exact ⟨t + t', d * d', fun k hk => by simp [ht k hk, ht' k hk], mul_mem hd hd', (marked_mul hd').symm⟩
  inv_mem' := by
    rintro _ ⟨t, d, ht, hd, rfl⟩
    exact ⟨-t, d⁻¹, fun k hk => by simp [ht k hk], inv_mem hd, (marked_inv hd).symm⟩

theorem marked_mem (ht : ∀ k : Coordinate n, i ≤ k → t k = 0) (hd : d ∈ fixing A) : marked t d ∈ markGroup i A :=
  ⟨t, d, ht, hd, rfl⟩

theorem marked_mem_all (t : Coordinate n → ZMod 3) (hd : d ∈ fixing A) : marked t d ∈ markGroup (20 * n) A :=
  marked_mem (fun k hk => absurd k.2 (not_lt.2 hk)) hd

/-- Marks before `i` and keys that fix the first three letters, which are what should hide the mark on `i`. -/
def hiders (i : Coordinate n) : Subgroup (Tuple n (Key n)) := markGroup i ∅

theorem mark_mem_hiders {i k : Coordinate n} (h : k < i) : mark k ∈ hiders i :=
  mark_eq_marked k ▸ marked_mem (fun _ hk => Pi.single_eq_of_ne (h.trans_le hk).ne' _) (one_mem _)

theorem key_mem_hiders (i : Coordinate n) (h : ∀ p : Fin n, p.val < 3 → d p = p) : (fun _ => d) ∈ hiders i :=
  marked_zero d ▸ marked_mem (fun _ _ => rfl) (mem_fixing.2 fun p hp => h p (by simpa using hp))

/-- Marks on any coordinates normalize the subgroup. -/
theorem marked_mem_normalizer (t : Coordinate n → ZMod 3) (hd : d ∈ fixing A) :
    marked t d ∈ Subgroup.normalizer (markGroup i A : Set (Tuple n (Key n))) := by
  refine Subgroup.mem_normalizer_fintype ?_
  rintro _ ⟨t', d', ht', hd', rfl⟩
  rw [marked_mul hd', marked_inv hd, marked_mul (inv_mem hd)]
  exact marked_mem (fun k hk => by simp [ht' k hk]) (mul_mem (mul_mem hd hd') (inv_mem hd))

/-- To recognize a member of the subgroup, read its key off a coordinate that is never marked. -/
theorem mem_markGroup_iff (i : Coordinate n) (g : Tuple n (Key n)) : g ∈ markGroup i A ↔
    (∀ p : Fin n, p.val < 3 ∨ p ∈ A → g i p = p) ∧
      ∀ k : Coordinate n, ∃ t : ZMod 3, (i.val ≤ k.val → t = 0) ∧ g i * cycle n ^ t.val = g k := by
  constructor
  · rintro ⟨t, d, ht, hd, rfl⟩
    rw [show marked t d i = d by simp [marked, ht i le_rfl]]
    exact ⟨mem_fixing.1 hd, fun k => ⟨t k, ht k, rfl⟩⟩
  · rintro ⟨key, marks⟩
    choose t ht eq using marks
    exact ⟨t, g i, ht, mem_fixing.2 key, funext eq⟩

/-! ## Drawing a mask -/

/-- Correct a permutation, one swap at a time, so that it fixes the given letters. -/
def fixLetters (letters : List (Fin n)) (σ : Key n) : Key n := letters.foldr (fun p τ => swap p (τ p) * τ) σ

theorem fixLetters_apply (σ : Key n) : ∀ letters : List (Fin n), ∀ p ∈ letters, fixLetters letters σ p = p
  | p' :: letters, p, hp => by
    show swap p' (fixLetters letters σ p') (fixLetters letters σ p) = p
    by_cases eq : p = p'
    · rw [eq, swap_apply_right]
    · have fixed := fixLetters_apply σ letters p ((List.mem_cons.1 hp).resolve_left eq)
      rw [swap_apply_of_ne_of_ne (by rwa [fixed]) ((Equiv.injective _).ne eq), fixed]

theorem fixLetters_mul (σ : Key n) : ∀ letters : List (Fin n), (∀ p ∈ letters, d p = p) →
    fixLetters letters (σ * d) = fixLetters letters σ * d
  | [], _ => rfl
  | p :: letters, h => by
    show swap p (fixLetters letters (σ * d) p) * fixLetters letters (σ * d) = _
    rw [fixLetters_mul σ letters fun p hp => h p (List.mem_cons_of_mem _ hp), Perm.mul_apply, h p List.mem_cons_self]
    rfl

/-- A member of the subgroup, made from any marks and any key. -/
def drawMask (i : ℕ) (A : Finset (Fin n)) (coins : (Coordinate n → ZMod 3) × Key n) : Tuple n (Key n) :=
  marked (fun k => if k.val < i then coins.1 k else 0)
    (fixLetters ((List.finRange n).filter fun p => p.val < 3 ∨ p ∈ A) coins.2)

/-- A distribution on a subgroup that is invariant under the subgroup is uniform. -/
theorem uniformIn_eq {G : Type} [Group G] [Finite G] {H : Subgroup G} {μ : Law G} (mem : ∀ g ∈ μ.support, g ∈ H)
    (invariant : ∀ h ∈ H, μ.map (· * h) = μ) : uniformIn H = μ :=
  calc uniformIn H = μ.bind fun g => (uniformIn H).map (g * ·) :=
        (μ.bind_const _).symm.trans <| μ.bind_congr_support fun g hg =>
          (law_comp (law_mul_left (⟨g, mem g hg⟩ : H)) fun h : H => (h : G)).symm
    _ = (uniformIn H).bind fun h => μ.map (· * h) := μ.bind_comm ..
    _ = μ := (Law.bind_congr_support _ fun h hh => invariant h (mem_support_uniformIn.1 hh)).trans (Law.bind_const ..)

theorem uniformIn_markGroup : uniformIn (markGroup i A) = law (drawMask i A) := by
  refine uniformIn_eq (fun g hg => ?_) ?_
  · obtain ⟨coins, rfl⟩ := mem_support_law.1 hg
    exact marked_mem (fun k hk => ite_eq_right (not_lt.2 hk))
      (mem_fixing.2 fun p hp => fixLetters_apply _ _ p (by simpa using hp))
  · rintro _ ⟨t, d, ht, hd, rfl⟩
    refine (law_congr fun coins => ?_).trans
      (law_equiv ((Equiv.addRight t).prodCongr (Equiv.mulRight d)) (drawMask i A))
    refine (marked_mul hd).trans (congrArg₂ marked (funext fun k => ?_) (fixLetters_mul _ _ fun p hp => ?_).symm)
    · by_cases hk : k.val < i
      · simp [hk]
      · simp [hk, ht k (not_lt.1 hk)]
    · exact mem_fixing.1 hd p (by simpa using hp)

end KeysThatCompose.Counting
