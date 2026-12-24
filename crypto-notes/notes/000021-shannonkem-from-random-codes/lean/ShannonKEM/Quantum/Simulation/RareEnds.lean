import ShannonKEM.Quantum.Simulation.TagEnds
import ShannonKEM.Quantum.Chain.Streams
import ShannonKEM.Quantum.Games.Views
import ShannonKEM.Quantum.Reprogramming.Unpredictable
/-!
# Changing the ends of a few tags

Such a change affects a hash query only if it asks for one of those ends, and a decapsulation query only
if its tag has one of the old or new ends. If both are unlikely for every fixed query, the attacker does
not notice.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function Params Chain Reprogramming
set_option exponentiation.threshold 600
variable {P : Params} {seed : Seed} {H : P.Hash} {q : Bits P.HashInput}

/-- A tag is named by a salt, a possible sum of a chain, and a message. -/
abbrev TagName (P : Params) : Type := Bits (Fin 256) × Bits (Fin 208 ⊕ Fin P.m)

/-- The input that asks for the end of a tag. -/
def endInput (seed : Seed) (ξ : TagName P) : Bits P.HashInput :=
  hashInput 5 1 seed (fun i => bitAt (ξ.2 ∘ inl) i) (ξ.1 ⧺ ξ.2 ∘ inr)

def tagNameOf (q : Bits P.HashInput) : TagName P :=
  (pointOf q ∘ inl, (fun i : Fin 208 => linkOf q ⟨i, by omega⟩) ⧺ pointOf q ∘ inr)

theorem tagNameOf_endInput (ξ : TagName P) : tagNameOf (endInput seed ξ) = ξ :=
  Prod.ext rfl (funext fun | inl i => bitAt_val (ξ.2 ∘ inl) i | inr _ => rfl)

theorem IsSecond.endInput_eq (h : IsSecond seed q) : endInput seed (tagNameOf q) = q := by
  refine Eq.trans (congrArg₂ (hashInput 5 1 seed) (funext fun i => ?_)
    (funext (by rintro (_ | _) <;> rfl))) h.1
  by_cases low : i.1 < 208
  exacts [bitAt_of_lt _ low, (dite_eq_right low).trans (h.2 i (by omega)).symm]

/-- The function `H` with the given ends of the tags. -/
def withEnds (seed : Seed) (H : P.Hash) (ends : TagName P → Block) : P.Hash :=
  fun q => if IsSecond seed q then ends (tagNameOf q) else H q

theorem isPart_ends (seed) : IsPart (fun (H : P.Hash) ξ => H (endInput seed ξ)) (withEnds seed) := by
  refine ⟨fun H ends => funext fun ξ => ?_, fun H => funext fun q => ?_, fun H a b => funext fun q => ?_⟩
  · have second : IsSecond seed (endInput seed ξ) := isSecond (fun _ h => dite_eq_right (Nat.not_lt.2 h)) _
    rw [withEnds, ite_eq_left second, tagNameOf_endInput]
  · rw [withEnds]
    split_ifs with second
    exacts [congrArg H second.endInput_eq, rfl]
  · simp only [withEnds]
    split_ifs <;> rfl

theorem sameOffTags_withEnds (seed) (H : P.Hash) (ends) : SameOffTags seed (withEnds seed H ends) H :=
  fun _ h => ite_eq_right h

variable {ends ends' : TagName P → Block}

theorem preKey_withEnds (y x) : preKey (withEnds seed H ends) (seed ⧺ y) x = preKey H (seed ⧺ y) x :=
  (sameOffTags_withEnds seed H ends).preKey_eq y x

theorem withEnds_coinsInput (x) : withEnds seed H ends (coinsInput seed (withEnds seed H ends) x 1) =
    ends (tagNameOf (coinsInput seed H x 1)) := by
  rw [(sameOffTags_withEnds seed H ends).coinsInput_eq, withEnds, ite_eq_left (isSecond_coinsInput H x)]

theorem encrypt_withEnds (size : Sizes P) (y) {x : P.Point}
    (same : ends' (tagNameOf (coinsInput seed H x 1)) = ends (tagNameOf (coinsInput seed H x 1))) :
    encrypt (withEnds seed H ends') (seed ⧺ y) x = encrypt (withEnds seed H ends) (seed ⧺ y) x := by
  have off : SameOffTags seed (withEnds seed H ends') (withEnds seed H ends) :=
    fun _ h => (ite_eq_right h).trans (ite_eq_right h).symm
  rw [encrypt, encrypt, encryptWith_congr (off.agree 1) (off.agree 2), encryptWith_eq size,
    encryptWith_eq size, Sum.elim_comp_inl]
  refine congrArg _ (funext fun p => ?_)
  have := position_lt p
  have := size.sender
  rw [coins_apply, coins_apply]
  by_cases second : position p / 1088 = 1
  · rw [second, withEnds_coinsInput, withEnds_coinsInput, same]
  · rw [off.stream_eq x (by omega) second]

/-- A tag with this salt changes, and its old or its new end is `block`. -/
def Affects (ends ends' : TagName P → Block) (salt : Bits (Fin 256)) (block : Block) : Prop :=
  ∃ ξ, ξ.1 = salt ∧ ends' ξ ≠ ends ξ ∧ (ends ξ = block ∨ ends' ξ = block)

theorem recoverBySearch_withEnds (size : Sizes P) (y) {ct : P.Ciphertext}
    (unaffected : ¬ Affects ends ends' (saltOf ct) (tagEnd ct)) :
    recoverBySearch (withEnds seed H ends') (seed ⧺ y) ct =
      recoverBySearch (withEnds seed H ends) (seed ⧺ y) ct := by
  have valid (μ) : encrypt (withEnds seed H ends') (seed ⧺ y) (saltOf ct ⧺ μ) = ct ↔
      encrypt (withEnds seed H ends) (seed ⧺ y) (saltOf ct ⧺ μ) = ct := by
    have salt : (tagNameOf (coinsInput seed H (saltOf ct ⧺ μ) 1)).1 = saltOf ct := rfl
    have tag (ends) (h : encrypt (withEnds seed H ends) (seed ⧺ y) (saltOf ct ⧺ μ) = ct) :=
      ((tagEnd_encrypt _ y _).trans (withEnds_coinsInput _)).symm.trans (congrArg tagEnd h)
    constructor <;> intro h
    · rwa [encrypt_withEnds size y (ends := ends)
        (by_contra fun ne => unaffected ⟨_, salt, ne, .inr (tag _ h)⟩)] at h
    · rwa [encrypt_withEnds size y (ends := ends)
        (by_contra fun ne => unaffected ⟨_, salt, ne, .inl (tag _ h)⟩)]
  simp only [recoverBySearch, valid, preKey_withEnds]

variable {L : QuantumLevel} {S : ℕ} {r : Resources} {f : L.Observer S} (hL : L.IsSpecified)
  (X : L.params.Implementation) (hf : IsProgramWithin r f) (focus : Focus S) (real : Bool) (seed : Seed)
  (y : Bits (Fin L.params.ℓA × Fin L.params.k)) (ζ : Seed) (xs : Fin S → L.params.Point)
  (H : L.params.Hash) {α : Type} (μ : Law α) {ends : TagName L.params → Block}
  {changed : α → TagName L.params → Block}

/-- The stage with the given ends of the tags. -/
def stageWithEnds (ends : TagName L.params → Block) : L.params.Stage S :=
  simulatedStage (withEnds seed H ends) (seed ⧺ y) ζ xs

include hL hf

/-- If the challenges keep their tags, only the oracles change. -/
theorem similar_of_rare_ends {p : ℝ} (p0 : 0 ≤ p)
    (challenges : ∀ a s, changed a (tagNameOf (coinsInput seed H (xs s) 1)) =
      ends (tagNameOf (coinsInput seed H (xs s) 1)))
    (inputs : ∀ ξ, μ.pr (changed · ξ ≠ ends ξ) ≤ p)
    (tags : ∀ salt block, μ.pr (fun a => Affects ends (changed a) salt block) ≤ p) :
    Similar (624 * p * r.work)
      (μ.ex fun a => play X f focus real (stageWithEnds seed y ζ xs H (changed a)))
      (play X f focus real (stageWithEnds seed y ζ xs H ends)) := by
  obtain ⟨E, hE, eq⟩ := hf
  have same (a) : (stageWithEnds seed y ζ xs H ends).SameChallenges
      (stageWithEnds seed y ζ xs H (changed a)) := by
    have kept (s) := encrypt_withEnds (sizes hL) y (challenges a s)
    simp only [Stage.SameChallenges, stageWithEnds, simulatedStage, preKey_withEnds, kept]
  simp only [play, eq, μ.ex_comm]
  refine (Similar.ex _ fun final => (Similar.ex _ fun random => ?_).mono (Law.ex_const ..).le).mono
    (Law.ex_const ..).le
  have := similar_of_unpredictable hE rfl (show 0 < hashGates by decide) (hashGates_le_cost hL)
    ((stageWithEnds seed y ζ xs H ends).flaggedOracles X final focus) μ
    (fun a => (stageWithEnds seed y ζ xs H (changed a)).flaggedOracles X final focus)
    ((stageWithEnds seed y ζ xs H ends).inputWith X final real random) p0 ?_
  · rwa [Law.ex_congr _ fun a => congrArg _ ((same a).input_eq X final real random).symm] at this
  rintro (_ | _) q
  · refine le_trans (Law.pr_mono _ fun a ne => ?_) (inputs (tagNameOf (P := L.params) q))
    refine fun kept => ne ((same a).hash_eq X final focus ?_).symm
    simp only [stageWithEnds, simulatedStage, withEnds, kept]
  · refine le_trans (Law.pr_mono _ fun a ne => by_contra fun kept => ne ?_)
      (tags (saltOf (X.relabel (seed ⧺ y) q)) (tagEnd (X.relabel (seed ⧺ y) q)))
    refine ((same a).decaps_eq X final focus fun _ => ?_).symm
    simp only [stageWithEnds, simulatedStage]
    exact recoverBySearch_withEnds (sizes hL) y kept

/-- **Rare changes to the ends of the tags go unnoticed.** -/
theorem near_of_rare_ends (few : S ≤ 2 ^ 20) (inputs : ∀ ξ, μ.pr (changed · ξ ≠ ends ξ) ≤ 1 / 2 ^ 352)
    (tags : ∀ salt block, μ.pr (fun a => Affects ends (changed a) salt block) ≤ 1 / 2 ^ 352) :
    Near (1 / 2 ^ 166 + √(r.work / 2 ^ 341))
      (μ.ex fun a => play X f focus real (stageWithEnds seed y ζ xs H (changed a)))
      (play X f focus real (stageWithEnds seed y ζ xs H ends)) := by
  -- Call the change off in the rare case that it would touch a challenge.
  obtain ⟨name, hname⟩ : ∃ name : Fin S → TagName L.params,
    ∀ s, tagNameOf (coinsInput seed H (xs s) 1) = name s := ⟨_, fun _ => rfl⟩
  obtain ⟨safe, cases⟩ : ∃ safe : α → TagName L.params → Block, ∀ a,
      safe a = ends ∧ (∃ s, changed a (name s) ≠ ends (name s)) ∨
        safe a = changed a ∧ ∀ s, changed a (name s) = ends (name s) :=
    ⟨fun a => if ∀ s, changed a (name s) = ends (name s) then changed a else ends, fun a => by
      dsimp only
      split_ifs with h
      exacts [.inr ⟨rfl, h⟩, .inl ⟨rfl, not_forall.1 h⟩]⟩
  have range (ends) := hf.isProbability X focus real (stageWithEnds seed y ζ xs H ends)
  have similar := similar_of_rare_ends hL X hf focus real seed y ζ xs H μ (ends := ends) (changed := safe)
    (p := 1 / 2 ^ 352) (by positivity)
    (fun a s => by rcases cases a with ⟨h, -⟩ | ⟨h, kept⟩ <;> rw [h]; rw [hname, kept])
    (fun ξ => le_trans (Law.pr_mono _ fun a => by
      rcases cases a with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      exacts [absurd rfl, id]) (inputs ξ))
    fun salt block => le_trans (Law.pr_mono _ fun a => by
      rcases cases a with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      exacts [fun ⟨_, _, ne, _⟩ => absurd rfl ne, id]) (tags salt block)
  refine Near.trans ?_ ((similar.near' (.ex fun _ => range _) (range _)).mono ?_)
  · have rare := μ.pr_exists_le_card_mul_const fun s => inputs (name s)
    rw [Fintype.card_fin, ← ex_oneIf] at rare
    have : (S : ℝ) ≤ 2 ^ 20 := by exact_mod_cast few
    refine .of_abs_le_sq (μ.ex_nonneg _ fun _ => (range _).1) (μ.ex_nonneg _ fun _ => (range _).1)
      (by positivity) (by norm_num) ((Law.abs_ex_sub_le _ fun a => ?_).trans (rare.trans (by linarith)))
    rcases cases a with ⟨h, touched⟩ | ⟨h, -⟩ <;> rw [h]
    · obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (range ends) (range (changed a))
      rw [oneIf_pos touched, abs_sub_le_iff]
      constructor <;> linarith
    · rw [sub_self, abs_zero]
      exact oneIf_nonneg _
  · rcases le_total r.work 0 with h | h
    · exact (Real.sqrt_eq_zero_of_nonpos (by linarith)).trans_le (Real.sqrt_nonneg _)
    · exact Real.sqrt_le_sqrt (by linarith)

end ShannonKEM.KEM.Simulation
