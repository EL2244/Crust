import NearLinearGoldreich.Rounds.OneRound
import NearLinearGoldreich.Rounds.OneTimePad
import NearLinearGoldreich.Rounds.Shape

/-! # All rounds (Section 9.4)

The matrix that a round looks up is replaced by the matrix of the next round, until the addresses are so short that a uniform
matrix can serve as the seed. The advantages, the errors and the numbers of products of the rounds add. -/
open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NearLinearGoldreich.Rounds
open Finset Function Pke

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A pseudorandom matrix with addresses of d bits that has the hidden shape, up to errors of probability δ. Given the public
coins, the errors in a row depend only on the secret of that row. -/
structure ShapedMatrix (L : Layout) (Rest : Type) [Fintype Rest] (s : Finset ι) (Λ d₀ d S : ℕ) (ε δ : ℝ) : Type 1 where
  (Pub Secret : Type)
  [finitePub : Finite Pub]
  [nonemptyPub : Nonempty Pub]
  [finiteSecret : Finite Secret]
  [nonemptySecret : Nonempty Secret]
  Ξ : Pub × (FullRow L ι Rest → Secret) → V d × FullRow L ι Rest → F2
  error : Pub → Secret → V d × FullRow L ι Rest → F2
  pseudorandom : Pseudorandom S ε Ξ
  rare : ∀ p x, (unif Secret).pr (error p · x = 1) ≤ δ
  shape : ∀ ω, HasShape s Λ d₀ fun x => Ξ ω x + error ω.1 (ω.2 x.2) x

attribute [instance] ShapedMatrix.finitePub ShapedMatrix.nonemptyPub ShapedMatrix.finiteSecret ShapedMatrix.nonemptySecret

variable {L : Layout} {Rest : Type} [Fintype Rest] {s : Finset ι} {Λ Λ' d₀ d d' q S S' t : ℕ} {ε ε' δ : ℝ}

/-- A uniform matrix with short addresses is its own seed. -/
theorem uniform_matrix (short : d ≤ d₀) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : Nonempty (ShapedMatrix L Rest s Λ d₀ d S ε δ) := by
  obtain ⟨pad⟩ : Nonempty (V d ↪ V d₀) := Embedding.nonempty_of_card_le (by simpa using Nat.pow_le_pow_right two_pos short)
  have distinct : Injective fun x : V d × FullRow L ι Rest => (x.2, pad x.1) := fun x y same =>
    Prod.ext (pad.injective (congrArg Prod.snd same)) (congrArg Prod.fst same)
  exact ⟨{ Pub := Unit
           Secret := V d₀ → F2
           Ξ := fun ω x => ω.2 x.2 (pad x.1)
           error := fun _ _ _ => 0
           pseudorandom := (Pseudorandom.of_law_eq (law_prod_const fun _ => (law_equiv (Equiv.curry (FullRow L ι Rest) (V d₀) F2).symm
             fun y (x : V d × FullRow L ι Rest) => y (x.2, pad x.1)).trans (law_restrict distinct))).mono le_rfl hε
           rare := fun _ _ => by simpa [Law.pr] using hδ
           shape := fun ω => ⟨0, 0, fun α _ => pad α, fun γ r => ω.2 r γ, Filtration.zero _, zero_mem _, fun x => by simp⟩ }⟩

/-- **Lemma 9.5.** A round on new blocks lengthens the addresses of a shaped matrix. -/
theorem add_round [NeZero L.T] {i : ι} (W : Round L (FullRow L ι Rest) Λ d d' q S t ε) (M : ShapedMatrix L Rest s Λ' d₀ d' S' ε' δ)
    (new : i ∉ s) (le : Λ ≤ Λ') (size : S' + Fintype.card (V d × FullRow L ι Rest) * (t + 1) ≤ S) :
    Nonempty (ShapedMatrix L Rest (insert i s) (Λ' + 1) d₀ d S' (ε' + ε) (δ + 1 / 2 ^ q)) := by
  choose lookup simple isSimple rewrites using fun (ω : W.Pub × (FullRow L ι Rest → W.Secret)) r =>
    W.rewrites ω.1 fun y => ω.2 (withBlocks i y r)
  let digest (p : W.Pub) (x : V d × FullRow L ι Rest) : V d' × FullRow L ι Rest := (W.ζ p x.1 (x.2.1 i), x.2)
  let coins : (W.Pub × M.Pub) × (FullRow L ι Rest → W.Secret × M.Secret) ≃
      (W.Pub × (FullRow L ι Rest → W.Secret)) × M.Pub × (FullRow L ι Rest → M.Secret) :=
    ⟨fun ω => ((ω.1.1, fun r => (ω.2 r).1), ω.1.2, fun r => (ω.2 r).2), fun ω => ((ω.1.1, ω.2.1), fun r => (ω.1.2 r, ω.2.2 r)),
      fun _ => rfl, fun _ => rfl⟩
  have circuit (R : V d' × FullRow L ι Rest → F2) : HasCirc (fun p x => R (digest p x)) (Fintype.card (V d × FullRow L ι Rest) * t) :=
    .pi_const fun x => W.circuit x.1 (x.2.1 i) fun γ => R (γ, x.2)
  have padded := replace_lookup (Pub := W.Pub) (Ω := FullRow L ι Rest → W.Secret) digest
    (fun ω x => lookup ω (withBlocks i 0 x.2) x.1 (x.2.1 i)) W.pseudorandom M.pseudorandom circuit (by rwa [add_assoc, ← mul_add_one])
  have pseudorandom := padded.comp_key (law_bijective coins.bijective)
  simp only [coins, Equiv.coe_fn_mk] at pseudorandom
  refine ⟨{ Pub := W.Pub × M.Pub
            Secret := W.Secret × M.Secret
            Ξ := _
            error := fun p σ x => M.error p.2 σ.2 (digest p.1 x) + W.error p.1 σ.1 x.1
            pseudorandom := pseudorandom
            rare := fun p x => ?_
            shape := fun ω => ?_ }⟩
  · have either (a b : F2) : a + b = 1 → a = 1 ∨ b = 1 := by decide +revert
    have later := (pr_unif_snd (Ξ := W.Secret) (M.error p.2 · (digest p.1 x) = 1)).trans_le (M.rare p.2 (digest p.1 x))
    have now := (pr_unif_fst (Ξ := M.Secret) (W.error p.1 · x.1 = 1)).trans_le (W.rare p.1 x.1)
    refine le_trans (Law.pr_mono _ fun σ => ?_) (le_trans (Law.pr_or_le _ _ _) (add_le_add later now))
    exact either (M.error p.2 σ.2 (digest p.1 x)) (W.error p.1 σ.1 x.1)
  · have shape := (M.shape (ω.1.2, fun r => (ω.2 r).2)).round new le (isSimple (ω.1.1, fun r => (ω.2 r).1)) (W.ζ ω.1.1)
    refine (congrArg (HasShape (insert i s) (Λ' + 1) d₀) (funext fun x => ?_)).mpr shape
    have own : withBlocks i (x.2.1 i) (withBlocks i 0 x.2) = x.2 := by simp [withBlocks]
    have identity := rewrites (ω.1.1, fun r => (ω.2 r).1) (withBlocks i 0 x.2) x.1 (x.2.1 i)
    simp only [own] at identity
    have cancel (θ e v s ξ e' : F2) : θ + e = v + s → θ + (v + ξ) + (e' + e) = s + (ξ + e') := by decide +revert
    dsimp only [digest]
    exact cancel _ _ _ _ _ _ identity

/-- Rounds that shorten d bits to `next d`, as long as d is above d₀, give a shaped matrix. -/
theorem all_rounds {N : ℕ} {next : ℕ → ℕ} (players : 0 < L.T) (shorter : ∀ d, next d ≤ d) (hε : 0 ≤ ε)
    (rounds : ∀ d, d₀ ≤ d → d ≤ N → Nonempty (Round L (FullRow L ι Rest) Λ d (next d) q S t ε))
    (size : S' + 2 ^ N * Fintype.card (FullRow L ι Rest) * (t + 1) ≤ S) (s : Finset ι) :
    ∀ d ≤ N, next^[#s] d ≤ d₀ → Nonempty (ShapedMatrix L Rest s (Λ + #s) d₀ d S' (#s * ε) (#s * (1 / 2 ^ q))) := by
  have : NeZero L.T := ⟨players.ne'⟩
  induction s using Finset.induction_on with
  | empty => exact fun d _ short => uniform_matrix short (by simp) (by simp)
  | insert i s new ih =>
    intro d hd enough
    rcases le_total d d₀ with short | long
    · exact uniform_matrix short (by positivity) (by positivity)
    rw [card_insert_of_notMem new] at enough ⊢
    obtain ⟨W⟩ := rounds d long hd
    obtain ⟨M⟩ := ih (next d) ((shorter d).trans hd) enough
    rw [Nat.cast_succ, add_one_mul, add_one_mul]
    refine add_round W M new (Nat.le_add_right ..) (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _) size)
    rw [Fintype.card_prod (V d)]
    exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right two_pos hd)

end NearLinearGoldreich.Rounds
