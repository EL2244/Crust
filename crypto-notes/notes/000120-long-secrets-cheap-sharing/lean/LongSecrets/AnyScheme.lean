import LongSecrets.Statements
import LongSecrets.Linear.Equivalence
import LongSecrets.Linear.Shamir
/-!
# The step works for any scheme (Section 2.3)

The step uses only the margin of the schemes that it starts from, so they need not be multilinear. Privacy is argued as in the
paper's proof of Lemma 6.2: the shares of a set can be sampled given the pieces that it might learn.
-/
noncomputable section
namespace LongSecrets
open Finset Function

namespace Scheme
variable {S : Type} {n j v t : ℕ} {c : ℝ} {Γ : AccessStructure n} {P I A B : Finset (Fin n)}

theorem nonempty_secrets (σ : Scheme n S) : Nonempty S := (Nat.card_pos_iff.1 (Nat.zero_lt_two.trans_le σ.two_secrets)).1

instance nonempty_share (σ : Scheme n S) (i : Fin n) : Nonempty (σ.Share i) :=
  ⟨σ.share σ.nonempty_secrets.some σ.nonemptyCoins.some i⟩

theorem ratio_nonneg (σ : Scheme n S) : 0 ≤ σ.ratio :=
  Real.iSup_nonneg fun _ => div_nonneg (Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 Nat.card_pos)) σ.bits_pos.le

/-- A party outside `P` holds no bits. -/
theorem HasMargin.bits_eq_zero {σ : Scheme n S} (h : σ.HasMargin Γ P j v) {p : Fin n} (hp : p ∉ P) : bits (σ.Share p) = 0 := by
  have := h.others_get_nothing p hp
  rw [bits, Nat.card_unique, Nat.cast_one, Real.logb_one]

/-- Members outside `P` are of no use to a set. -/
theorem HasMargin.privateFor_of_inter {σ : Scheme n S} (h : σ.HasMargin Γ P j v) (unauthorized : B ∉ Γ) (few : #(B ∩ P) ≤ j + v) :
    σ.PrivateFor B := by
  let fill (w : ∀ p : ↥(B ∩ P), σ.Share p) (p : B) : σ.Share p :=
    if hp : p.1 ∈ P then w ⟨p, mem_inter.2 ⟨p.2, hp⟩⟩ else (σ.nonempty_share p).some
  have filled (s) : law (σ.view B s) = (law (σ.view (B ∩ P) s)).map fill := by
    refine (law_congr fun r => funext fun p => ?_).trans (law_map _ _).symm
    by_cases hp : p.1 ∈ P
    exacts [by simp only [fill, dite_eq_left hp, view], (h.others_get_nothing p hp).elim _ _]
  intro s s'
  rw [filled, filled, h.privateFor _ inter_subset_right (fun h => unauthorized (Γ.isUpperSet inter_subset_left h)) few s s']

theorem ratio_le {σ : Scheme n S} (hc : 0 ≤ c) (h : ∀ p, bits (σ.Share p) ≤ c * bits S) : σ.ratio ≤ c :=
  Real.iSup_le (fun p => (div_le_iff₀ σ.bits_pos).2 (h p)) hc

end Scheme

/-! ## Sharing the pieces of a secret -/

/-- A way to split a secret into pieces, one for each element of `κ`. -/
structure Pieces (S κ T : Type) where
  two_secrets : 2 ≤ Nat.card S
  Coins : Type
  [finiteCoins : Finite Coins]
  [nonemptyCoins : Nonempty Coins]
  piece : S → Coins → κ → T

namespace Pieces
attribute [instance] finiteCoins nonemptyCoins
variable {S κ T : Type} {n : ℕ} (ρ : Pieces S κ T) {I : κ → Prop} {A B : Finset (Fin n)}

/-- The pieces in `I` determine the secret. -/
def Determine (I : κ → Prop) : Prop := ∃ combine : (Subtype I → T) → S, ∀ s r, combine (fun i => ρ.piece s r i) = s

/-- The distribution of the pieces in `I` does not depend on the secret. -/
def Hide (I : κ → Prop) : Prop := ∀ s s', (law fun r (i : Subtype I) => ρ.piece s r i) = law fun r (i : Subtype I) => ρ.piece s' r i

theorem hide_false : ρ.Hide fun _ => False := fun _ _ => Subsingleton.elim _ _

variable [Fintype κ]

/-- Share each piece independently, piece `i` with `σ i`. -/
@[reducible] def share (σ : κ → Scheme n T) : Scheme n S where
  two_secrets := ρ.two_secrets
  Coins := ρ.Coins × ∀ i, (σ i).Coins
  Share p := ∀ i, (σ i).Share p
  share s r p i := (σ i).share (ρ.piece s r.1 i) (r.2 i) p

variable {ρ} {σ : κ → Scheme n T}

theorem bits_share (p : Fin n) : bits ((ρ.share σ).Share p) = ∑ i, bits ((σ i).Share p) := by
  rw [bits, Nat.card_pi, Nat.cast_prod]
  exact Real.logb_prod _ _ fun i _ => Nat.cast_ne_zero.2 Nat.card_pos.ne'

/-- A set that recovers enough pieces recovers the secret. -/
theorem Determine.share (h : ρ.Determine I) (hσ : ∀ i, I i → (σ i).Reconstructs A) : (ρ.share σ).Reconstructs A := by
  obtain ⟨combine, combine_eq⟩ := h
  choose piece piece_eq using hσ
  exact ⟨fun w => combine fun i => piece i i.2 fun p => w p i,
    fun s r => (congrArg combine (funext fun i => piece_eq i i.2 _ _)).trans (combine_eq s r.1)⟩

/-- A set learns nothing if the pieces `I` that it might learn hide the secret, and all the other pieces are hidden from it. -/
theorem Hide.share (h : ρ.Hide I) (hσ : ∀ i, ¬I i → (σ i).PrivateFor B) : (ρ.share σ).PrivateFor B := by
  classical
  -- To sample the shares of `B` given the pieces in `I`, share a dummy in place of every other piece.
  let given (pieces : Subtype I → T) (i : κ) : T := if h : I i then pieces ⟨i, h⟩ else (σ i).nonempty_secrets.some
  let sample (pieces : Subtype I → T) : Law (∀ (p : B) (i : κ), (σ i).Share p) :=
    (Law.pi fun i => law ((σ i).view B (given pieces i))).map fun w p i => w i p
  have sampled (s) : law ((ρ.share σ).view B s) = (law fun r (i : Subtype I) => ρ.piece s r i).bind sample := by
    rw [law_prod, law_bind]
    refine congrArg _ (funext fun r => ?_)
    have unnoticed (i) : law ((σ i).view B (given (fun i => ρ.piece s r i) i)) = law ((σ i).view B (ρ.piece s r i)) := by
      by_cases h : I i
      exacts [by simp only [given, dite_eq_left h], hσ i h _ _]
    simp only [sample, unnoticed]
    rw [← law_pi_eq_pi, law_map]
    rfl
  intro s s'
  rw [sampled, sampled, h s s']

end Pieces

namespace Scheme
variable {S : Type} {n j v t : ℕ} {c : ℝ} {Γ : AccessStructure n} {P I A B : Finset (Fin n)}

/-- Split the secret into pieces with `τ`. For each `i` in `P`, read piece `i` as a secret, and share it independently with `σ i`. -/
@[reducible] def compose (τ : Scheme n S) (read : ∀ i, τ.Share i ↪ S) (σ : P → Scheme n S) : Scheme n S :=
  Pieces.share { two_secrets := τ.two_secrets, Coins := τ.Coins, piece := fun s r (i : P) => read i (τ.share s r i) } σ

variable {τ : Scheme n S} {read : ∀ i, τ.Share i ↪ S} {σ : P → Scheme n S}

theorem Reconstructs.compose (hτ : τ.Reconstructs I) (hI : I ⊆ P) (hσ : ∀ i : P, i.1 ∈ I → (σ i).Reconstructs A) :
    (τ.compose read σ).Reconstructs A := by
  obtain ⟨combine, combine_eq⟩ := hτ
  refine Pieces.Determine.share ⟨fun w => combine fun i => invFun (read i) (w ⟨⟨i, hI i.2⟩, i.2⟩), fun s r => ?_⟩ hσ
  exact (congrArg combine (funext fun i => leftInverse_invFun (read i).injective _)).trans (combine_eq s r)

theorem PrivateFor.compose (hτ : τ.PrivateFor I) (hσ : ∀ i : P, i.1 ∉ I → (σ i).PrivateFor B) :
    (τ.compose read σ).PrivateFor B :=
  Pieces.Hide.share (I := (·.1 ∈ I))
    (fun s s' => law_comp_congr (hτ s s') fun w (i : {i : P // i.1 ∈ I}) => read i.1 (w ⟨i.1, i.2⟩)) hσ

/-! ## Threshold schemes -/

/-- Any `t` of the parties in `P` determine the secret, and fewer leave it completely hidden. No share is longer than the secret, and
the parties outside `P` get nothing. -/
structure HasThreshold (τ : Scheme n S) (P : Finset (Fin n)) (t : ℕ) : Prop where
  enough : ∀ I : Finset (Fin n), t ≤ #(I ∩ P) → τ.Reconstructs I
  too_few : ∀ I : Finset (Fin n), #(I ∩ P) < t → τ.PrivateFor I
  bits_eq : ∀ i, bits (τ.Share i) = if i ∈ P then bits S else 0

/-- Shamir's scheme serves any set of secrets whose size is a prime power greater than `n`. -/
theorem exists_hasThreshold (size : IsPrimePow (Nat.card S)) (room : n < Nat.card S) (P : Finset (Fin n)) (ht : 1 ≤ t) :
    ∃ (τ : Scheme n S) (_ : ∀ i, τ.Share i ↪ S), τ.HasThreshold P t := by
  obtain ⟨p, k, prime, pos, card⟩ := (isPrimePow_nat_iff _).1 size
  have : Fact p.Prime := ⟨prime⟩
  have : Finite S := Nat.finite_of_card_ne_zero size.ne_zero
  have hk := pos.ne'
  have room' : Fintype.card (Fin n) < Nat.card (ZMod p) ^ k := by rwa [Fintype.card_fin, Nat.card_zmod, card]
  obtain ⟨e⟩ : Nonempty (S ≃ (Fin k → ZMod p)) := Finite.card_eq.1 (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, card])
  let T := LinearScheme.shamir (ZMod p) k P t
  refine ⟨{ two_secrets := size.two_le, Coins := T.Coins, Share := T.Share, share := fun s r i => T.share i (e s, r) },
    fun i => ⟨e.symm ∘ pad (ZMod p) (T.Share i) _, e.symm.injective.comp (pad_injective ?_)⟩,
    fun I enough => ?_, fun I too_few s s' => ?_, fun i => ?_⟩
  · exact (LinearScheme.size_shamir_le hk i).trans (Module.finrank_fin_fun _).ge
  · obtain ⟨recover, h⟩ := (T.reconstructs_iff hk I).2 (LinearScheme.reveals_shamir room' ht enough)
    exact ⟨fun w => e.symm (recover w), fun s r => e.symm_apply_eq.2 (h (e s) r)⟩
  · exact (T.privateFor_iff hk I).2 (LinearScheme.hides_shamir room' too_few) (e s) (e s')
  · refine (bits_eq_finrank_mul (F := ZMod p) (T.Share i)).trans ?_
    rw [show Module.finrank (ZMod p) (T.Share i) = _ from LinearScheme.size_shamir hk i]
    split_ifs
    · rw [bits, bits, ← card, Nat.card_zmod, Nat.cast_pow, Real.logb_pow]
    · simp

/-! ## A larger set leaves fewer parties out -/

/-- **The step adds one to the margin.** The pieces have threshold `|P| - j`, and piece `i` is shared among the parties other
than `i`. -/
theorem hasMargin_compose (hj : j < #P) (hτ : τ.HasThreshold P (#P - j)) (hσ : ∀ i, (σ i).HasMargin Γ (P.erase i) j v) :
    (τ.compose read σ).HasMargin Γ P j (v + 1) where
  others_get_nothing p hp :=
    have (i : P) := (hσ i).others_get_nothing p (mt mem_of_mem_erase hp)
    inferInstanceAs (Subsingleton (∀ i, (σ i).Share p))
  reconstructs A hAP authorized size :=
    -- An authorized set of size `j` recovers the pieces of the parties that it leaves out, which are just enough.
    (hτ.enough (P \ A) (by rw [inter_eq_left.2 sdiff_subset, card_sdiff_of_subset hAP, size])).compose sdiff_subset fun i hi =>
      (hσ i).reconstructs A (subset_erase.2 ⟨hAP, (mem_sdiff.1 hi).2⟩) authorized size
  privateFor B hBP unauthorized size := by
    by_cases small : #B ≤ j + v
    · exact (hτ.too_few ∅ (by simpa using hj)).compose fun i _ =>
        (hσ i).privateFor_of_inter unauthorized ((card_le_card inter_subset_left).trans small)
    · -- A larger set may learn the pieces of the parties that it leaves out, but it leaves out too few.
      refine (hτ.too_few (P \ B) (by rw [inter_eq_left.2 sdiff_subset, card_sdiff_of_subset hBP]; omega)).compose fun i hi =>
        (hσ i).privateFor_of_inter unauthorized ?_
      -- For the piece of one of its own members, the set is one party short, and so within the old margin.
      rw [inter_erase, inter_eq_left.2 hBP, card_erase_of_mem (by simpa using hi)]
      omega

/-- A party holds a share of every piece but its own. -/
theorem ratio_compose_le (hP : P.Nonempty) (hσ : ∀ i, (σ i).HasMargin Γ (P.erase i) j v) (ratio : ∀ i, (σ i).ratio ≤ c) :
    (τ.compose read σ).ratio ≤ (#P - 1) * c := by
  have one_le : 1 ≤ #P := card_pos.2 hP
  obtain ⟨i⟩ := hP.to_subtype
  have nonneg : 0 ≤ (#P - 1) * c := mul_nonneg (sub_nonneg.2 (mod_cast one_le)) ((σ i).ratio_nonneg.trans (ratio i))
  refine ratio_le nonneg fun p => ?_
  rw [Pieces.bits_share]
  by_cases hp : p ∈ P
  · rw [← add_sum_erase univ _ (mem_univ (⟨p, hp⟩ : P)), (hσ ⟨p, hp⟩).bits_eq_zero (notMem_erase p P), zero_add]
    refine (sum_le_card_nsmul _ _ _ fun i _ => (σ i).bits_le (ratio i) p).trans_eq ?_
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_sub one_le, Nat.cast_one, mul_assoc]
  · rw [sum_eq_zero fun i _ => (hσ i).bits_eq_zero (mt mem_of_mem_erase hp)]
    exact mul_nonneg nonneg τ.bits_pos.le

end Scheme

/-- **The step of Section 2.3,** for any scheme, with its cost. -/
theorem margin_step_for_any_scheme : MarginStepForAnyScheme := by
  intro S n c Γ P j v size room hj h
  choose σ margin ratio using fun i : P => h i i.2
  obtain ⟨τ, read, threshold⟩ := Scheme.exists_hasThreshold size room P (Nat.sub_pos_of_lt hj)
  exact ⟨τ.compose read σ, Scheme.hasMargin_compose hj threshold margin, Scheme.ratio_compose_le (card_pos.1 (by omega)) margin ratio⟩

end LongSecrets
