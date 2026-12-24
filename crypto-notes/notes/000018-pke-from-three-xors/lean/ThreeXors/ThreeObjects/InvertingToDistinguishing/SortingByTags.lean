import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.UniversalTopology
import ThreeXors.Background.Probability.UniformPairsAndRestrictions
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples

/-! # Sorting the samples by a tag

A form of Lemma 15.10. Split each hyperedge into a tag and a body. An adversary would like to see G samples for every
tag, with uniform bodies. This does not help it to find the key, because an inverter can make such a view by sorting its
own random samples.

1. An inverter can check candidate keys against the outputs. So if the function is one-way, a short list contains the
   key with probability at most 1/2 (`list_unpredictable_of_one_way`).
2. With n tags, divide the samples into G groups of nB, and take from each group one sample with each tag
   (`sortedSamples`). Some group misses some tag with probability at most nG/2^B (`pr_tag_missing_le`).
3. If no tag is missing, the selected bodies are uniform and independent. So given the sorted samples, a short list
   contains the key with probability at most 1/2 + 1/8 (`sorting_by_tags`). -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace AnyPredicate
open Pke KeySearch
open CellTable (sel sel_none sel_some half_pow)
open LocalSamples (hasCirc_select_by_tag)
open SampleTests (so_pair)

/-! ## Lists of candidates -/

/-- List-unpredictability (Definition 15.9) passes from the view v and the key κ to a pair v', κ' that can be simulated
without gates. The map φ turns a uniform outcome of the first experiment into one of the second, π makes the new view
from the old one, and ρ recovers the old key from the new one. -/
theorem list_unpredictable_transfer {Ω Ω' X X' K K' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
    [Bits X] [Bits X'] [Bits K] [Bits K'] {v : Ω → X} {κ : Ω → K} {v' : Ω' → X'} {κ' : Ω' → K'} {τ s : ℕ} {δ : ℝ}
    (h : Hid v κ τ s δ) (φ : Ω → Ω') (π : X → X') (ρ : K' → K)
    (hφ : law φ = unif Ω') (hπ : IsProj π) (hρ : IsProj ρ)
    (view : ∀ ω, π (v ω) = v' (φ ω)) (key : ∀ ω, ρ (κ' (φ ω)) = κ ω) :
    Hid v' κ' τ s δ := fun L _ C short small => by
  have translate : IsProj fun (list : L → K') l => ρ (list l) := by fun_prop
  calc ((unif Ω').pr fun ω' => ∃ l, C (v' ω') l = κ' ω')
      = (unif Ω).pr fun ω => ∃ l, C (v' (φ ω)) l = κ' (φ ω) := by rw [← hφ, pr_law]
    _ ≤ (unif Ω).pr fun ω => ∃ l, ρ (C (π (v ω)) l) = κ ω :=
        Law.pr_mono _ fun ω ⟨l, found⟩ => ⟨l, by rw [view, found, key]⟩
    _ ≤ δ := h L _ short (translate.comp_circ (small.comp_proj hπ))

/-- A short list that contains the key is as good as the key, because the inverter can check each candidate. So the key
of a one-way function is list-unpredictable, with probability 1/2, given the hypergraph and the outputs. -/
theorem list_unpredictable_of_one_way {u k M s τ : ℕ} {P : V k → F2} (hu : u ≤ τ) (hk : k ≤ τ) (hM : M ≤ 2 ^ τ)
    (oneWay : Inv P u M (s + 2 ^ (10 * τ + 10))) :
    Hid (fun ω : (Fin M → Hyperedge u k) × Key u => (ω.1, labs P ω.2 ω.1)) Prod.snd τ s (1 / 2) := by
  intro L _ C short small
  obtain ⟨select, selectSmall, finds⟩ := exists_key_selector P L hu hk hM short
  refine le_trans (Law.pr_mono _ fun ω ⟨l, found⟩ => ?_) (oneWay _ (small.share selectSmall))
  exact finds ((ω.1, labs P ω.2 ω.1), C (ω.1, labs P ω.2 ω.1)) l congr(labs P $found ω.1)

/-! ## The sorting circuit

Tags have the type Tg and bodies the type Z. The samples come in G groups of N. -/

variable {Tg Z : Type} {G N : ℕ}

/-- For r = (t, g), the body and the output of the last sample in group g that has the tag t, or (z₀, 0) if there is
none. The argument w has G groups of N hyperedges, each split into a tag and a body, and their outputs. -/
def sampleWithTag (z₀ : Z) (w : (Fin G × Fin N → Tg × Z) × (Fin G × Fin N → F2)) (r : Tg × Fin G) : Z × F2 :=
  (sel (fun b => (w.1 (r.2, b)).1) r.1 N).elim (z₀, 0) fun b => ((w.1 (r.2, b)).2, w.2 (r.2, b))

/-- The sorted view: for each tag and each group, the body and the output of one sample of that group with that tag. -/
def sortedSamples (z₀ : Z) (w : (Fin G × Fin N → Tg × Z) × (Fin G × Fin N → F2)) :
    (Tg × Fin G → Z) × (Tg × Fin G → F2) :=
  (fun r => (sampleWithTag z₀ w r).1, fun r => (sampleWithTag z₀ w r).2)

/-- Sorting costs one search through N samples for each tag and each group. -/
theorem hasCirc_sortedSamples [Fintype Tg] [Bits Tg] [Faithful Tg] [Bits Z] (z₀ : Z) :
    HasCirc (sortedSamples (Tg := Tg) (G := G) (N := N) z₀)
      (Fintype.card Tg * G * (N * (2 * len Tg + 3 * (len Z + 1)))) := by
  have search (r : Tg × Fin G) : HasCirc (sampleWithTag (N := N) z₀ · r) (N * (2 * len Tg + 3 * len (Z × F2))) := by
    unfold sampleWithTag
    exact hasCirc_select_by_tag (by fun_prop) (by fun_prop) r.1 (z₀, 0) N
  have unzip : IsProj fun p : Tg × Fin G → Z × F2 => (fun r => (p r).1, fun r => (p r).2) := by fun_prop
  exact (unzip.comp_circ (.pi_const search)).mono (by simp)

/-- With n tags and G groups of nB samples, some group misses some tag with probability at most nG/2^B. -/
theorem pr_tag_missing_le [Fintype Tg] [Nonempty Tg] {n B : ℕ} (hn : Fintype.card Tg = n) :
    ((unif (Fin G × Fin (n * B) → Tg)).pr fun Λ => ∃ r : Tg × Fin G, ∀ b, Λ (r.2, b) ≠ r.1) ≤
      (n * G : ℕ) * (1 / 2) ^ B := by
  have someTag : 0 < n := hn ▸ Fintype.card_pos
  have nonneg : 0 ≤ 1 - 1 / (n : ℝ) := Nat.one_sub_one_div_cast_nonneg n
  -- A union bound over the tags t and the groups g.
  refine (Law.pr_exists_le_card_mul_const _ (p := (1 / 2) ^ B) fun (t, g) => ?_).trans_eq (by simp [hn])
  calc ((unif (Fin G × Fin (n * B) → Tg)).pr fun Λ => ∀ b, Λ (g, b) ≠ t)
      = (unif (Fin (n * B) → Tg)).pr fun tags => ∀ b, tags b ≠ t := by
        rw [← law_restrict (Prod.mk_right_injective (β := Fin (n * B)) g), pr_law]
    _ = ((1 - 1 / n) ^ n) ^ B := by rw [pr_unif_forall (· ≠ t), Law.pr_not, pr_unif_eq, hn, Fintype.card_fin, pow_mul]
    _ ≤ (1 / 2) ^ B := by gcongr; exact half_pow someTag

/-- Fix the tags Λ of all samples so that every group has every tag. Then sorting copies the samples at fixed, distinct
indices S, which have the right tags and do not depend on the bodies or the outputs. -/
theorem sortedSamples_of_no_tag_missing (z₀ : Z) (Λ : Fin G × Fin N → Tg)
    (h : ¬∃ r : Tg × Fin G, ∀ b, Λ (r.2, b) ≠ r.1) :
    ∃ S : Tg × Fin G → Fin G × Fin N, Function.Injective S ∧ (∀ r, Λ (S r) = r.1) ∧
      ∀ (A : Fin G × Fin N → Z) (y : Fin G × Fin N → F2),
        sortedSamples z₀ (fun c => (Λ c, A c), y) = (fun r => A (S r), fun r => y (S r)) := by
  have succeeds (r : Tg × Fin G) : ∃ b, sel (fun b => Λ (r.2, b)) r.1 N = some b :=
    Option.ne_none_iff_exists'.1 fun failed => h ⟨r, fun b => sel_none failed b b.2⟩
  choose index found using succeeds
  have hasTag (r : Tg × Fin G) : Λ (r.2, index r) = r.1 := sel_some (L := fun b => Λ (r.2, b)) (found r)
  -- A selected index determines its tag and its group.
  have distinct : Function.Injective fun r => (r.2, index r) :=
    Function.LeftInverse.injective (g := fun c => (Λ c, c.1)) fun r => Prod.ext (hasTag r) rfl
  exact ⟨_, distinct, hasTag, fun A y => by simp only [sortedSamples, sampleWithTag, found, Option.elim_some]⟩

/-- If there are at most 2^τ tags and samples, and a hyperedge has at most τ² bits, then sorting and checking the
candidates together take polynomially many gates. -/
theorem sorting_and_checking_size_le {n B τ tagBits bodyBits : ℕ}
    (tags : n ≤ 2 ^ τ) (samples : G * (n * B) ≤ 2 ^ τ) (length : tagBits + bodyBits ≤ τ * τ) :
    n * G * (n * B * (2 * tagBits + 3 * (bodyBits + 1))) + 2 ^ (10 * τ + 10) ≤ 2 ^ (11 * τ + 11) := by
  have : τ * τ < 2 ^ τ * 2 ^ τ := Nat.mul_self_lt_mul_self Nat.lt_two_pow_self
  have oneSample : 2 * tagBits + 3 * (bodyBits + 1) ≤ 4 * (2 ^ τ * 2 ^ τ) := by omega
  calc _ = n * (G * (n * B)) * (2 * tagBits + 3 * (bodyBits + 1)) + 2 ^ (10 * τ + 10) := by ring
    _ ≤ 2 ^ τ * 2 ^ τ * (4 * (2 ^ τ * 2 ^ τ)) + 2 ^ (10 * τ + 10) := by gcongr
    _ = 2 ^ (4 * τ + 2) + 2 ^ (10 * τ + 10) := by ring
    _ ≤ 2 ^ (11 * τ + 10) + 2 ^ (11 * τ + 10) := by gcongr <;> omega
    _ = 2 ^ (11 * τ + 11) := by ring

/-! ## The sorted samples hide the key

Here `ℓ x (t, z)` is the output under the key x at the hyperedge with tag t and body z. -/

/-- What the inverter has: G groups of N hyperedges, and their outputs. -/
def viewBeforeSorting {K : Type} (G N : ℕ) (ℓ : K → Tg × Z → F2) :
    (Fin G × Fin N → Tg × Z) × K → (Fin G × Fin N → Tg × Z) × (Fin G × Fin N → F2) :=
  fun (edges, x) => (edges, fun c => ℓ x (edges c))

/-- The view of Lemma 15.10: G bodies for every tag, and the outputs at these hyperedges. -/
def viewAfterSorting {K : Type} (G : ℕ) (ℓ : K → Tg × Z → F2) :
    (Tg × Fin G → Z) × K → (Tg × Fin G → Z) × (Tg × Fin G → F2) :=
  fun (bodies, x) => (bodies, fun r => ℓ x (r.1, bodies r))

section
variable [Fintype Tg] [Nonempty Tg] [Bits Tg] [Faithful Tg] [Finite Z] [Nonempty Z] [Bits Z] {n B τ s : ℕ}

/-- Sorting raises the probability of listing the key by at most the probability that a tag is missing. This holds for
any way ℓ of making outputs. -/
theorem list_unpredictable_after_sorting {K : Type} [Finite K] [Nonempty K] [Bits K] {ℓ : K → Tg × Z → F2} {δ : ℝ}
    (hn : Fintype.card Tg = n)
    (hidden : Hid (viewBeforeSorting G (n * B) ℓ) Prod.snd τ (s + n * G * (n * B * (2 * len Tg + 3 * (len Z + 1)))) δ) :
    Hid (viewAfterSorting G ℓ) Prod.snd τ s (δ + (n * G : ℕ) * (1 / 2) ^ B) := by
  intro L _ C short small
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  set success := (unif _).pr fun ω => ∃ l, C (viewAfterSorting G ℓ ω) l = ω.2 with success_eq
  -- The inverter sorts its samples and runs C. Its success is averaged first over the bodies and the key.
  let Index := Fin G × Fin (n * B)
  let successGiven (Λ : Index → Tg) : ℝ := (unif ((Index → Z) × K)).pr fun (bodies, x) =>
    ∃ l, C (sortedSamples z₀ (viewBeforeSorting G (n * B) ℓ (fun c => (Λ c, bodies c), x))) l = x
  have inverter : (unif (Index → Tg)).ex successGiven ≤ δ := by
    let join : (Index → Tg) × (Index → Z) × K ≃ (Index → Tg × Z) × K :=
      (Equiv.prodAssoc ..).symm.trans ((Equiv.arrowProdEquivProdArrow ..).symm.prodCongr (.refl K))
    have rarely := hidden L _ short (small.comp (hn ▸ hasCirc_sortedSamples (Tg := Tg) z₀))
    rwa [← law_bijective join.bijective, pr_law, pr_unif_prod] at rarely
  -- If the tags Λ leave none missing, the selected bodies are uniform, and C gets the view that it expects.
  let TagMissing (Λ : Index → Tg) : Prop := ∃ r : Tg × Fin G, ∀ b, Λ (r.2, b) ≠ r.1
  have complete (Λ) (noneMissing : ¬TagMissing Λ) : successGiven Λ = success := by
    obtain ⟨S, distinct, hasTag, copies⟩ := sortedSamples_of_no_tag_missing z₀ Λ noneMissing
    rw [success_eq, ← so_pair (law_restrict (Ω := Z) distinct) (law_id (Ω := K)), pr_law]
    simp only [successGiven, viewBeforeSorting, viewAfterSorting, copies, hasTag, Index]
  calc success ≤ (unif (Index → Tg)).ex fun Λ => successGiven Λ + if TagMissing Λ then 1 else 0 := by
        refine Law.const_le_ex _ fun Λ => ?_
        split_ifs with missing
        · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (Law.pr_nonneg _ _))
        · rw [complete Λ missing, add_zero]
    _ = (unif (Index → Tg)).ex successGiven + (unif (Index → Tg)).pr TagMissing := by
        rw [Law.ex_add, Law.pr_eq _ TagMissing]
    _ ≤ δ + (n * G : ℕ) * (1 / 2) ^ B := add_le_add inverter (pr_tag_missing_le hn)

/-- **A form of Lemma 15.10 (Sorting).** Let `split` divide the bits of a hyperedge into its tag and its body. If the
function is one-way, then its key is list-unpredictable, with probability 5/8, given G samples for each of n tags. -/
theorem sorting_by_tags {u k M : ℕ} {P : V k → F2}
    (split : Hyperedge u k ≃ Tg × Z) (free : IsProj split) (length : len Tg + len Z = k * u)
    (hn : Fintype.card Tg = n) (fewTags : n ≤ 2 ^ τ) (hu : u ≤ τ) (hk : k ≤ τ) (hM : M ≤ 2 ^ τ)
    (enough : G * (n * B) ≤ M) (largeGroups : 8 * (n * G) ≤ 2 ^ B)
    (oneWay : Inv P u M (s + 2 ^ (11 * τ + 11))) :
    Hid (viewAfterSorting G fun x a => edgeOutput P x (split.symm a)) Prod.snd τ s (5 / 8) := by
  have size := sorting_and_checking_size_le fewTags (enough.trans hM) (length.trans_le (Nat.mul_le_mul hk hu))
  set s' := s + n * G * (n * B * (2 * len Tg + 3 * (len Z + 1)))
  -- The key is hard to list given all M samples,
  have givenAll := list_unpredictable_of_one_way (s := s') hu hk hM fun A small => oneWay A (small.mono (by omega))
  -- hence given G groups of them, with each hyperedge split,
  have givenGroups :
      Hid (viewBeforeSorting G (n * B) fun x a => edgeOutput P x (split.symm a)) Prod.snd τ s' (1 / 2) := by
    obtain ⟨index⟩ : Nonempty (Fin G × Fin (n * B) ↪ Fin M) := Function.Embedding.nonempty_of_card_le (by simpa)
    have uniform : (law fun (A : Fin M → Hyperedge u k) c => split (A (index c))) = unif _ :=
      (law_comp (law_restrict index.injective) fun A c => split (A c)).trans
        (law_pi_unif fun _ => law_bijective split.bijective)
    exact list_unpredictable_transfer givenAll _ (fun w => (fun c => split (w.1 (index c)), fun c => w.2 (index c))) id
      (so_pair uniform law_id) (by fun_prop) .id (fun ω => by simp [viewBeforeSorting, labs]) fun _ => rfl
  -- and hence given the sorted samples, since a tag is missing with probability at most 1/8.
  have rarelyMissing : ((n * G : ℕ) : ℝ) * (1 / 2) ^ B ≤ 1 / 8 := by
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : n * G * 8 ≤ 1 * 2 ^ B)
  exact fun L _ C short small => (list_unpredictable_after_sorting hn givenGroups L C short small).trans (by linarith)

end

/-! ## Short names

The project `block-ciphers` uses these short names. It unfolds `sampleWithTag` and `sortedSamples` under the names
`so_sel` and `so_G`, so those two are written out again. -/

alias so_move := list_unpredictable_transfer
alias so_bad := pr_tag_missing_le

@[inherit_doc sampleWithTag]
def so_sel (z₀ : Z) (w : (Fin G × Fin N → Tg × Z) × (Fin G × Fin N → F2)) (r : Tg × Fin G) : Z × F2 :=
  (sel (fun b => (w.1 (r.2, b)).1) r.1 N).elim (z₀, 0) fun b => ((w.1 (r.2, b)).2, w.2 (r.2, b))

@[inherit_doc sortedSamples]
def so_G (z₀ : Z) (w : (Fin G × Fin N → Tg × Z) × (Fin G × Fin N → F2)) : (Tg × Fin G → Z) × (Tg × Fin G → F2) :=
  (fun r => (so_sel z₀ w r).1, fun r => (so_sel z₀ w r).2)

theorem so_circ [Fintype Tg] [Bits Tg] [Faithful Tg] [Bits Z] (z₀ : Z) :
    HasCirc (so_G (Tg := Tg) (G := G) (N := N) z₀) (Fintype.card Tg * G * (N * (2 * len Tg + 3 * (len Z + 1)))) :=
  hasCirc_sortedSamples z₀

theorem so_good (z₀ : Z) (Λ : Fin G × Fin N → Tg) (h : ¬∃ r : Tg × Fin G, ∀ b, Λ (r.2, b) ≠ r.1) :
    ∃ S : Tg × Fin G → Fin G × Fin N, Function.Injective S ∧ (∀ r, Λ (S r) = r.1) ∧
      ∀ (A : Fin G × Fin N → Z) (y : Fin G × Fin N → F2),
        so_G z₀ (fun c => (Λ c, A c), y) = (fun r => A (S r), fun r => y (S r)) :=
  sortedSamples_of_no_tag_missing z₀ Λ h

end AnyPredicate
