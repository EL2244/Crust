import SecretSBoxes.Cipher.Key.Search
import SecretSBoxes.Cipher.Middle
import SecretSBoxes.OtherConstructions.Statements
import SecretSBoxes.Scheme.Format.Programs
import SecretSBoxes.Scheme.Scales
import BlockCiphers.Definitions.SecretSBoxes
import Shared.Probability.Part
import ThreeXors.Paper.Translation.Conclusions
import ThreeXors.Paper.Translation.GateLists

/-!
# The other constructions in the working terms of `block-ciphers`

There, a linear map is a matrix of bits, a circuit reads one string, the number of samples is an integer power of `N`, and the
size is a power of two.
-/

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false -- `Fin 2` and `F2` are the same type
noncomputable section
namespace SecretSBoxes.OtherConstructions
open Complexity Filter Bridges
open Cipher (Column EntriesInvertible)
open BlockCiphers.SecretSBoxes (LinearLayer mix EntrywiseInvertible Position blocks FeistelDesign FourBranchDesign IsFeistel
  IsPmac KeyRecoveryIsHard CodebookRecoveryIsHard GivesEncryption)

variable {r a a' K K' w m M Z : ℕ}

/-! ## The constructions -/

theorem exists_matrix (L : Column K w ≃+ Column K w) : ∃ A : LinearLayer K w, ∀ x, L x = mix A x := by
  refine ⟨fun i t j s => L (Pi.single j (Pi.single s 1)) i t, fun x => funext₂ fun i t => ?_⟩
  rw [Cipher.apply_eq_sum_entries, Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Scheme.xor_eq_sum K _).symm
  exact (Cipher.additive_eq_sum ((Pi.evalAddMonoidHom _ t).comp (Cipher.entry L i j)) (x j)).trans (Scheme.xor_eq_sum w _).symm

theorem entrywiseInvertible {L : Column K w ≃+ Column K w} {A : LinearLayer K w} (same : ∀ x, L x = mix A x)
    (invertible : EntriesInvertible L) : EntrywiseInvertible A := by
  refine ⟨fun x y equal => L.injective ((same x).trans (equal.trans (same y).symm)), fun (x : Column K w) ⟨j, only⟩ i zero => ?_⟩
  have single : Pi.single j (x j) = x := Function.update_eq_iff.2 ⟨rfl, fun l other => ((only l).2 other).symm⟩
  refine (only j).1 ((injective_iff_map_eq_zero (Cipher.entry L i j)).1 (invertible i j).1 (x j) ?_) rfl
  exact (congrFun ((congrArg L single).trans (same x)) i).trans zero

theorem feistel_design {Λ : Fin 3 → (Column K w ≃+ Column K w)} (admissible : ∀ round, EntriesInvertible (Λ round)) :
    ∃ enc, FeistelDesign K w enc ∧ ∀ S, feistel Λ S = enc (tables S) := by
  choose A same using fun round => exists_matrix (Λ round)
  refine ⟨_, ⟨A, fun round => entrywiseInvertible (same round) (admissible round), rfl⟩, fun S => ?_⟩
  refine congrArg (Fin.foldl 3) (funext₃ fun x round b => ?_)
  rw [same]
  fin_cases b <;> rfl

theorem isFeistel {Λ : Fin 3 → (Column K w ≃+ Column K w)} (admissible : ∀ round, EntriesInvertible (Λ round)) (S : Key 3 K w) :
    IsFeistel K w (feistel Λ S) := by
  obtain ⟨_, ⟨A, invertible, rfl⟩, same⟩ := feistel_design admissible
  exact ⟨(tables S · 0), (tables S · 1), A,
    fun round => ⟨fun i => (S round 0 i).injective, fun i => (S round 1 i).injective, invertible round⟩, same S⟩

theorem fourBranch_design (Λ : Fin 5 → Fin 2 → (Column K w ≃+ Column K w)) :
    ∃ enc, FourBranchDesign K w enc ∧ ∀ S, fourBranchFeistel Λ S = enc (tables S) := by
  choose A same using fun round side => exists_matrix (Λ round side)
  refine ⟨_, ⟨A, fun round side x y equal => ?_, rfl⟩, fun S => ?_⟩
  · exact (Λ round side).injective ((same _ _ x).trans (equal.trans (same _ _ y).symm))
  refine congrArg (Fin.foldl 5) (funext₃ fun x round b => ?_)
  rw [same, same]
  fin_cases b <;> rfl

/-- A MAC, as a function on blocks of one branch. -/
def onBlocks (f : Column K w → Word w) (x : Block 1 K w) : Block 1 1 w := fun _ _ => f (x 0)

theorem isPmac (S : Fin K → Table w) (g : Table w) : IsPmac K w (onBlocks (pmac S g)) :=
  ⟨S, g, funext₃ fun (x : Block 1 (K + 1) w) _ _ => congrArg g <| funext fun t => congrArg (x 0 0 t + ·) <|
    (Finset.sum_apply t _ fun i => S i (x 0 i.succ)).trans (Scheme.xor_eq_sum K _).symm⟩

theorem HardToLearn.onBlocks {C : Set (Column K w → Word w)} (hard : HardToLearn C M Z) : HardToLearn (onBlocks '' C) M Z := by
  intro A small
  have wrap : IsProj fun p : (Fin M → Column K w × Word w) × Column K w =>
      (fun i => (fun _ : Fin 1 => (p.1 i).1, fun _ _ : Fin 1 => (p.1 i).2), fun _ : Fin 1 => p.2) := by fun_prop
  obtain ⟨f, mem, fails⟩ := hard _ (((IsProj.apply 0).comp (.apply 0)).comp_circ (small.comp_proj wrap))
  refine ⟨_, ⟨f, mem, rfl⟩, lt_of_le_of_lt ?_ fails⟩
  rw [pr_samples, pr_samples, ← pr_unif_equiv (.piCongrRight fun _ : Fin M => (Equiv.funUnique (Fin 1) (Column K w)).symm)]
  exact Law.pr_mono _ fun x right y => congrFun₂ (right fun _ => y) 0 0

/-! ## The assumptions -/

/-- The bits of a block. -/
def flat (x : Block a K w) (p : Position a K w) : F2 := x p.1 p.2.1 p.2.2

theorem flat_isProj : IsProj (flat (a := a) (K := K) (w := w)) := by unfold flat; fun_prop

/-- The first `m` samples, as one string. -/
def firstSamples (few : m ≤ M) (data : Fin M → Block a K w × Block a' K' w)
    (q : Fin m × (Position a K w ⊕ Position a' K' w)) : F2 :=
  Sum.elim (flat (data (q.1.castLE few)).1) (flat (data (q.1.castLE few)).2) q.2

theorem firstSamples_isProj (few : m ≤ M) : IsProj fun data : Fin M → Block a K w × Block a' K' w => firstSamples few data :=
  .pi fun q =>
    have sample : IsProj fun data : Fin M → Block a K w × Block a' K' w => data (q.1.castLE few) := .apply _
    (IsProj.apply q.2).comp (.sumElim (flat_isProj.comp sample.fst) (flat_isProj.comp sample.snd))

/-- A circuit that fails with `M` samples also fails with the first `m` of them. -/
theorem prob_lt_half (few : m ≤ M) {f : Block a K w → Block a' K' w} {E : (Fin m → Block a K w) → Prop} {F}
    (fails : (samples f M).pr F < 1 / 2) (imp : ∀ x : Fin M → _, (E fun i => x (i.castLE few)) → F fun i => (x i, f (x i))) :
    ThreeXors.prob (ThreeXors.tuples (blocks a K w) m) E < 1 / 2 := by
  refine (Rat.cast_lt (K := ℝ)).1 ((((((describes_bits w).tuples_unif K).tuples_unif a).tuples_unif m).prob_eq E).trans_lt ?_)
  rw [← pr_unif_comp (law_restrict (Fin.castLE_injective few))]
  exact ((Law.pr_mono _ imp).trans_lt fails).trans_eq (by norm_num)

/-- For all large `w`, the puzzle is hard with at least `N ^ n` samples and at least each allowed size `2 ^ j`. -/
def HardFor (hard : (w M Z : ℕ) → Prop) (n : ℕ) (allowed : (w j : ℕ) → Prop) : Prop :=
  ∀ᶠ w in atTop, ∀ j, allowed w j → ∃ M ≥ 2 ^ (n * w), ∃ Z ≥ 2 ^ j, hard w M Z

variable {hard : (w M Z : ℕ) → Prop} {n : ℕ} {allowed : ℕ → ℕ → Prop}

theorem HardFor.keyRecoveryIsHard (isHard : HardFor hard n allowed)
    {designs : ∀ w, ((Fin r → Fin 2 → Fin K → Table w) → Block a K w → Block a K w) → Prop}
    (reduce : ∀ w M Z, hard w M Z → ∃ encrypt, KeyIsHard encrypt M Z ∧ ∃ enc, designs w enc ∧ ∀ S, encrypt S = enc (tables S)) :
    KeyRecoveryIsHard (a := a) (K := K) (r := r) (s := 2) designs n allowed := by
  refine eventually_atTop.1 (isHard.mono fun w isHard j ok => ?_)
  obtain ⟨M, few, Z, room, isHard⟩ := isHard j ok
  obtain ⟨encrypt, isHard, enc, design, same⟩ := reduce w M Z isHard
  refine ⟨enc, design, fun (A : (_ → F2) → Fin r × Fin 2 × Fin K × Word w × Fin w → F2) small => ?_⟩
  have read : IsProj fun (y : Fin r × Fin 2 × Fin K × Word w × Fin w → F2) p q i v t => y (p, q, i, v, t) := by fun_prop
  obtain ⟨S, fails⟩ := isHard _ ((read.comp_circ (((hasCircuit_iff A).1 small).comp_proj (firstSamples_isProj few))).mono room)
  refine ⟨tables S, fun p q i => (S p q i).injective, ?_⟩
  rw [← same]
  refine prob_lt_half few fails fun x ⟨injective, equivalent⟩ => ?_
  exact ⟨fun p q i => .ofBijective (α := Word w) (β := Word w) _ (Function.Injective.bijective_of_finite (injective p q i)), rfl,
    (same _).trans equivalent⟩

theorem HardFor.codebookRecoveryIsHard (isHard : HardFor hard n allowed) {C : ∀ w, (Block a K w → Block a' K' w) → Prop}
    (reduce : ∀ w M Z, hard w M Z → ∃ D, HardToLearn D M Z ∧ ∀ f ∈ D, C w f) :
    CodebookRecoveryIsHard (a := a) (K := K) (a' := a') (K' := K') C n allowed := by
  refine eventually_atTop.1 (isHard.mono fun w isHard j ok (A : (_ → F2) → Position a' K' w → F2) small => ?_)
  obtain ⟨M, few, Z, room, isHard⟩ := isHard j ok
  obtain ⟨D, isHard, subset⟩ := reduce w M Z isHard
  have read : IsProj fun (y : Position a' K' w → F2) b i t => y (b, i, t) := by fun_prop
  have write : IsProj fun p : (Fin M → Block a K w × Block a' K' w) × Block a K w =>
      Sum.elim (firstSamples few p.1) (flat p.2) :=
    .sumElim ((firstSamples_isProj few).comp IsProj.id.fst) (flat_isProj.comp IsProj.id.snd)
  obtain ⟨f, mem, fails⟩ := isHard _ ((read.comp_circ (((hasCircuit_iff A).1 small).comp_proj write)).mono room)
  exact ⟨f, subset f mem, prob_lt_half few fails fun x right y => funext₃ fun b i t => congrFun (right y) (b, i, t)⟩

/-! ## The conclusions -/

theorem givesPublicKeys_of {assumption : (ℕ → ℕ → Prop) → Prop} {ρ : ℝ} (gives : GivesEncryption assumption) (enough : n ≤ ρ)
    (reduce : ∀ allowed, HardFor hard n allowed → assumption allowed) : GivesPublicKeys hard ρ := by
  have many (w : ℕ) : 2 ^ (n * w) ≤ ⌊(N w : ℝ) ^ ρ⌋₊ :=
    ((pow_mul' 2 n w).trans (floor_N_rpow_natCast w n).symm).trans_le (floor_N_rpow_mono w enough)
  refine ⟨fun isHard => encryption_polynomial (gives.1 fun c => reduce _ ?_), fun ⟨δ, pos, isHard⟩ => ?_⟩
  · exact (isHard c).mono fun w isHard j small =>
      ⟨_, many w, _, (Nat.pow_le_pow_right two_pos small).trans (pow_mul' 2 c w).le, isHard⟩
  · obtain ⟨s, s_pos, root⟩ := Scheme.exists_root_le pos
    obtain ⟨-, obfuscation, encryption⟩ := gives.2 s s_pos <| reduce _ <| isHard.mono fun w isHard j small =>
      ⟨_, many w, _, Nat.pow_le_pow_right two_pos (le_trans small (root w)), isHard⟩
    exact ⟨encryption_exponential encryption, obfuscation.onDescriptions.for_gate_lists⟩

end SecretSBoxes.OtherConstructions
