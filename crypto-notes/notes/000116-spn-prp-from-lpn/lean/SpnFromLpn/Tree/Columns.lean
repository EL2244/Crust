import SpnFromLpn.Tree.Mixing
import SpnFromLpn.Tree.Shuffles

/-!
# What the right stream supplies to a column

A block of the table belongs to one address in each subtree. It holds a shuffle for each of the 256 pairs of cards at the
two roots. A bit of a stream is a balanced function of the card, so sums of such bits are even functions.

This file checks that Theorem 7.1 applies to these blocks, and that many steps of the right stream give every column what
the weak PRF needs: a uniform block of shuffles, or a uniform even function to multiply with the left stream.
-/

noncomputable section
namespace SpnFromLpn.Decks
open Complexity Cryptography Equiv Filter Matrix

/-- The group `Γ`: a shuffle for each pair of cards at the left and the right root. -/
abbrev Shuffles : Type := Str 4 × Str 4 → Shuffle

-- Shortcuts, which keep the search for instances small.
instance : Finite Shuffle := inferInstance
instance : Finite Shuffles := inferInstance
instance : Bits Shuffles := inferInstance
instance : Faithful Shuffles := ⟨fun _ _ h => funext fun p => Faithful.inj (funext fun j => congrFun h ⟨p, j⟩)⟩

/-- All the cards but one. -/
abbrev Fifteen : Type := {d : Str 4 // d ≠ 0}

instance : Finite Fifteen := inferInstance

/-- A function of even weight on the cards, given by fifteen of its values. -/
abbrev EvenFn : Type := Fifteen → F2

instance : Finite EvenFn := inferInstance

theorem card_fifteen : Nat.card Fifteen = 15 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, card_deck, Fintype.card_subtype_eq]

/-- The value of an even function at the card `u`. -/
def valueAt (u : Str 4) : EvenFn →ₗ[F2] F2 where
  toFun z := if h : u = 0 then ∑ d, z d else z ⟨u, h⟩
  map_add' _ _ := by split_ifs <;> simp [Finset.sum_add_distrib]
  map_smul' _ _ := by split_ifs <;> simp [Finset.mul_sum]

/-- The first wire after the shuffle `β`, plus a key bit. -/
def firstWire (β : Shuffle) (k : F2) : EvenFn := fun d => β.val d.val 0 + k

theorem valueAt_firstWire (β : Shuffle) (k : F2) (u : Str 4) : valueAt u (firstWire β k) = β.val u 0 + k := by
  change dite _ _ _ = _
  split_ifs with h
  swap
  · rfl
  have even : ∑ d, (β.val d 0 + k) = 0 :=
    (Equiv.sum_comp β.val fun y => y 0 + k).trans ((show ∀ k : F2, ∑ y : Str 4, (y 0 + k) = 0 by decide +kernel) k)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), Finset.sum_subtype (p := (· ≠ 0)) _ (by simp)] at even
  subst h
  exact (CharTwo.add_eq_zero.1 even).symm

/-- Cut the deck if an even function of the right card is 1. -/
def cuts (z : EvenFn) : Shuffles := fun p => cutIf (valueAt p.2 z)

/-- **The weak PRF can be built on these cuts** (compare Lemma 8.7, whose cuts depend on both cards). -/
theorem isCut_cuts : IsCut cuts where
  perfect := Group.isPerfect_def.2 <| eq_top_of_normal (Subgroup.commutator_normal ⊤ ⊤) fun _ => by
    obtain ⟨g, h, ne⟩ := exists_shuffles_not_commute
    exact ⟨_, Subgroup.commutator_mem_commutator (Subgroup.mem_top fun _ => g) (Subgroup.mem_top fun _ => h),
      fun e => ne (commutatorElement_eq_one_iff_mul_comm.1 e)⟩
  map_add _ _ := funext fun _ => by simp only [cuts, Pi.mul_apply, map_add, cutIf_add]
  generates := eq_top_of_normal Subgroup.normalClosure_normal fun p => by
    refine ⟨_, Subgroup.subset_normalClosure ⟨firstWire 1 (1 - p.2 0), rfl⟩, ?_⟩
    simpa [cuts, valueAt_firstWire] using cut_ne_one

/-! ## Steps of the right stream -/

/-- The block `γ`, consulted after a uniform shuffle of the right deck. -/
def spin (γ : Shuffles) : Law Shuffles := law fun (β : Shuffle) p => γ (p.1, β.val p.2)

/-- One step of the right stream followed by a gadget. The keys draw one block from `gadget`, and each column in `I` sees it
through a shuffle of its own. -/
def columnStep (I : Type) [Finite I] (gadget : Law Shuffles) : Law (I → Shuffles) := parallel I (gadget.map spin)

/-- A gadget that may take any value ends up giving each column a uniform block. -/
theorem shuffles_mix {gadget : Law Shuffles} (all : ∀ γ, γ ∈ gadget.support) :
    ∀ᶠ C : ℕ in atTop, ∀ (I : Type) [Finite I] (t : ℕ),
      Close (Nat.card I / 2 ^ t) (columnStep I gadget ^ (C * t)) (unif _) := by
  refine parallel_mixes fun N h => ?_
  have traps (γ) := h (spin γ) (Law.mem_support_map.2 ⟨γ, all γ, rfl⟩)
  have self (γ) : γ ∈ (spin γ).support := mem_support_law.2 ⟨1, rfl⟩
  refine eq_top_of_normal ⟨fun δ hδ γ => (traps γ).conj γ (self γ) δ hδ⟩ fun a => ?_
  refine ⟨_, (traps fun p => cutIf (p.2 0)).coset _ (self _) _ (mem_support_law.2 ⟨cutIf 1, rfl⟩), ?_⟩
  simp only [Pi.mul_apply, Pi.inv_apply, cutIf_apply, ite_true, cutIf_add, inv_mul_cancel_left]
  exact cutIf_one ▸ cut_ne_one

/-- The gate that multiplies the first wires of the two roots, under the key bits `k`. -/
def keyedProduct (k : F2 × F2) : Shuffles := fun p => cutIf ((p.1 0 + k.1) * (p.2 0 + k.2))

/-- One term of an inner product: the left wire times one even function of the right card, plus another. -/
def term (B : EvenFn × EvenFn) : Shuffles := fun p => cutIf (p.1 0 * valueAt p.2 B.1 + valueAt p.2 B.2)

/-- Many such gates give each column a uniform term. -/
theorem products_mix : ∀ᶠ C : ℕ in atTop, ∀ (I : Type) [Finite I] (t : ℕ),
    Close (Nat.card I / 2 ^ t) (columnStep I (law keyedProduct) ^ (C * t)) (law fun (B : I → _) x => term (B x)) := by
  let step (k : F2 × F2) (β : Shuffle) := Multiplicative.ofAdd (firstWire β k.2, k.1 • firstWire β k.2)
  have free (N) (h : ∀ μ ∈ (law fun k => law (step k)).support, Traps N μ) : N = ⊤ := by
    have unit (κ : F2) (d : Fifteen) :
        Multiplicative.ofAdd ((Pi.single d 1 : EvenFn), κ • (Pi.single d 1 : EvenFn)) ∈ N := by
      -- We find two shuffles whose first wires differ only at the cards `0` and `d`.
      obtain ⟨β, even, hβ⟩ := alternatingGroup.exists_extending_pair (α := Str 4) (ι := Bool) (by rw [card_deck]; simp)
        (x := fun b => if b then d.val else 0) (y := fun b => if b then 1 else 0)
        (by rintro (_ | _) (_ | _) <;> simp [d.2, d.2.symm]) (by unfold Function.Injective; decide)
      have zero : β 0 = 0 := hβ false
      have one : β d = 1 := hβ true
      obtain ⟨q, ne, within⟩ : ∃ q : Str 4, 0 ≠ q ∧ ∀ y, swap 0 q y 0 = y 0 := ⟨![0, 1, 0, 0], by decide +kernel⟩
      let β' : Shuffle := ⟨swap 0 q * β * swap 0 d.val, Perm.mem_alternatingGroup.2 <| by
        rw [map_mul, map_mul, Perm.sign_swap ne, Perm.sign_swap d.2.symm, Perm.mem_alternatingGroup.1 even]; decide⟩
      have differ : firstWire ⟨β, even⟩ 0 = firstWire β' 0 + Pi.single d 1 := funext fun e => by
        by_cases h : e = d
        · simp [firstWire, β', h, zero, one, within, -swap_apply_left]
        · simp [firstWire, β', h, within, swap_apply_of_ne_of_ne e.2 (Subtype.val_injective.ne h)]
      have mem := (h _ (mem_support_law.2 ⟨(κ, 0), rfl⟩)).coset _ (mem_support_law.2 ⟨β', rfl⟩) _
        (mem_support_law.2 ⟨⟨β, even⟩, rfl⟩)
      convert mem using 1
      rw [eq_inv_mul_iff_mul_eq]
      simp only [step, differ, smul_add, ← ofAdd_add, Prod.mk_add_mk]
    have line (κ : F2) (z : EvenFn) : Multiplicative.ofAdd (z, κ • z) ∈ N := by
      have zero : Multiplicative.ofAdd ((0 : EvenFn), κ • (0 : EvenFn)) ∈ N := by rw [smul_zero]; exact N.one_mem
      rw [← Finset.univ_sum_single z]
      refine Finset.sum_induction _ (fun z => Multiplicative.ofAdd (z, κ • z) ∈ N) (fun a b ha hb => ?_) zero fun d _ => ?_
      · rw [smul_add]
        exact N.mul_mem ha hb
      · obtain e | e := F2.eq_zero_or_one (z d) <;> rw [e]
        · rwa [Pi.single_zero]
        · exact unit κ d
    refine eq_top_iff.2 fun B _ => ?_
    have mem := N.mul_mem (line 0 (B.toAdd.1 - B.toAdd.2)) (line 1 B.toAdd.2)
    rwa [← ofAdd_add, Prod.mk_add_mk, sub_add_cancel, zero_smul, one_smul, zero_add] at mem
  filter_upwards [parallel_mixes free] with C hC I _ t
  let terms : (I → Multiplicative (EvenFn × EvenFn)) →* (I → Shuffles) := .mk' (fun B x => term (B x).toAdd) fun B B' => by
    funext x p
    simp only [term, Pi.mul_apply, toAdd_mul, Prod.fst_add, Prod.snd_add, map_add, ← cutIf_add]
    congr 1
    ring
  have lift : (parallel I (law fun k => law (step k))).map terms = columnStep I (law keyedProduct) := by
    simp only [columnStep, parallel, law_map, law_bind, Law.bind_map]
    refine Law.bind_congr _ fun k => (Law.pi_map _ fun _ B => term (Multiplicative.toAdd B)).symm.trans ?_
    refine congrArg (Law.iid · I) (law_congr fun β => funext fun p => congrArg cutIf ?_)
    change p.1 0 * valueAt p.2 (firstWire β k.2) + valueAt p.2 (k.1 • firstWire β k.2) = _
    rw [map_smul, valueAt_firstWire, smul_eq_mul, ← add_mul]
  have close := (hC I t).map terms
  rw [pow_map, lift] at close
  exact close

end SpnFromLpn.Decks
