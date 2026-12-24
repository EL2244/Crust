import SecretSBoxes.Cipher.Sanity
import SecretSBoxes.OtherConstructions.Statements

/-!
# Tests of the definitions for the other constructions

The networks are permutations and satisfy the equations that the argument starts from, and the matrices that they ask for
exist. The assumptions hold without samples, and those on learning a function fail with enough of them.
-/

set_option synthInstance.maxSize 4096
namespace SecretSBoxes.OtherConstructions
open Complexity Filter Function
open Cipher (Column EntriesInvertible)

variable {r a K w M Z : ℕ}

/-! ## The networks -/

theorem rounds_bijective {X : Type} [Finite X] {n : ℕ} (round : X → Fin n → X) (each : ∀ i, Injective (round · i)) :
    Bijective (Fin.foldl n round) := by
  refine Finite.injective_iff_bijective.1 ?_
  induction n with
  | zero => exact fun x y same => by simpa only [Fin.foldl_zero] using same
  | succ n ih =>
    intro x y same
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last] at same
    exact ih _ (fun i => each i.castSucc) (each _ same)

theorem feistel_bijective (Λ : Fin 3 → (Column K w ≃+ Column K w)) (S : Key 3 K w) : Bijective (feistel Λ S) :=
  rounds_bijective _ fun _ x y same => by
    have right : x 1 = y 1 := congrFun same 0
    have left : x 0 + _ = y 0 + _ := congrFun same 1
    rw [right, add_left_inj] at left
    exact funext (Fin.forall_fin_two.2 ⟨left, right⟩)

theorem fourBranchFeistel_bijective (Λ : Fin 5 → Fin 2 → (Column K w ≃+ Column K w)) (S : Key 5 K w) :
    Bijective (fourBranchFeistel Λ S) :=
  rounds_bijective _ fun _ x y same => by
    have h0 : x 0 = y 0 := congrFun same 3
    have h2 : x 2 = y 2 := congrFun same 1
    have h1 : x 1 + _ = y 1 + _ := congrFun same 0
    have h3 : x 3 + _ = y 3 + _ := congrFun same 2
    rw [h0, add_left_inj] at h1
    rw [h2, add_left_inj] at h3
    funext i
    fin_cases i
    exacts [h0, h1, h2, h3]

/-- In the network with two branches, rounds 1 and 3 add their outputs to one branch, and read words that the attacker sees. -/
theorem feistel_equation (Λ : Fin 3 → (Column K w ≃+ Column K w)) (S : Key 3 K w) (x : Block 2 K w) :
    feistel Λ S x 1 = x 0 + subWords (S 0 1) (Λ 0 (subWords (S 0 0) (x 1))) +
      subWords (S 2 1) (Λ 2 (subWords (S 2 0) (feistel Λ S x 0))) := by
  simp [feistel, Fin.foldl_succ]

/-- With four branches, rounds 2 and 4 do so, and their inputs are one round away from the plaintext and the ciphertext. -/
theorem fourBranchFeistel_equation (Λ : Fin 5 → Fin 2 → (Column K w ≃+ Column K w)) (S : Key 5 K w) (x : Block 4 K w) :
    let y := fourBranchFeistel Λ S x
    y 1 = x 2 + Λ 1 0 (subWords (S 1 0) (x 1 + Λ 0 0 (subWords (S 0 0) (x 0)))) +
      Λ 3 1 (subWords (S 3 1) (y 0 + Λ 4 0 (subWords (S 4 0) (y 3)))) := by
  simp [fourBranchFeistel, Fin.foldl_succ]

/-- Matrices with invertible entries exist for all large `N`. -/
theorem exists_entriesInvertible (K : ℕ) : ∀ᶠ w in atTop, ∃ L : Column K w ≃+ Column K w, EntriesInvertible L :=
  (eventually_gt_atTop (2 * K)).mono fun _ large =>
    (Cipher.exists_mds (by omega) (large.trans Nat.lt_two_pow_self).le).imp fun _ mds => mds.entriesInvertible

/-! ## The assumptions -/

/-- Without samples no circuit finds a key, unless all keys are equivalent. -/
theorem keyIsHard_without_samples {encrypt : Key r K w → Block a K w → Block a K w} {S S' : Key r K w}
    (differ : encrypt S ≠ encrypt S') : KeyIsHard encrypt 0 Z := by
  intro A _
  have same {T T' : Key r K w} (h : tables T = tables T') : T = T' :=
    funext₃ fun round layer i => DFunLike.coe_injective (congrFun₃ h round layer i)
  by_cases first : ∃ T, tables T = A Fin.elim0 ∧ encrypt T = encrypt S
  · obtain ⟨T, guess, right⟩ := first
    refine ⟨S', (Law.pr_eq_zero _ fun data ⟨T', guess', right'⟩ => differ ?_).trans_lt (by norm_num)⟩
    rw [Subsingleton.elim data Fin.elim0, ← guess] at guess'
    rw [← right, ← right', same guess']
  · exact ⟨S, (Law.pr_eq_zero _ fun data => by rwa [Subsingleton.elim data Fin.elim0]).trans_lt (by norm_num)⟩

theorem subWords_one (x : Column K w) : subWords (fun _ => 1) x = x := rfl

theorem subWords_addRight (x : Column K w) : subWords (fun _ => .addRight 1) x = x + 1 := rfl

/-- The network with two branches has inequivalent keys: add a constant after the last S-boxes. -/
theorem feistel_hard_without_samples [NeZero K] (pos : 1 ≤ w) (Λ : Fin 3 → (Column K w ≃+ Column K w)) :
    KeyIsHard (feistel Λ) 0 Z :=
  keyIsHard_without_samples (S := fun _ _ _ => 1)
    (S' := fun round layer _ => if round = 2 ∧ layer = 1 then .addRight 1 else 1) fun same => by
      have : (0 : Column K w) = 1 := by simpa [feistel, Fin.foldl_succ, subWords_one, subWords_addRight] using congrFun₂ same 0 1
      exact zero_ne_one (congrFun₂ this 0 ⟨0, pos⟩)

/-- So has the network with four branches. -/
theorem fourBranchFeistel_hard_without_samples [NeZero K] (pos : 1 ≤ w) (Λ : Fin 5 → Fin 2 → (Column K w ≃+ Column K w)) :
    KeyIsHard (fourBranchFeistel Λ) 0 Z :=
  keyIsHard_without_samples (S := fun _ _ _ => 1) (S' := fun round _ _ => if round = 4 then .addRight 1 else 1) fun same => by
      have : (1 : Column K w) = 0 := by
        simpa [fourBranchFeistel, Fin.foldl_succ, subWords_one, subWords_addRight] using (congrFun₂ same 0 0).symm
      exact one_ne_zero (congrFun₂ this 0 ⟨0, pos⟩)

section
variable {X Y : Type} [Bits X] [Bits Y]

/-- Without samples no circuit learns a class with two members. -/
theorem hardToLearn_without_samples [Finite X] [Nonempty X] {C : Set (X → Y)} (two : C.Nontrivial) : HardToLearn C 0 Z := by
  intro A _
  obtain ⟨f, mem, wrong⟩ := two.exists_ne fun x => A (Fin.elim0, x)
  refine ⟨f, mem, (Law.pr_eq_zero _ fun data right => wrong (funext fun x => ?_)).trans_lt (by norm_num)⟩
  rw [← right, Subsingleton.elim data Fin.elim0]

/-- Once every input is likely to occur among the samples, a circuit learns any class by looking the answer up. -/
theorem not_hardToLearn_of_many_samples [Fintype X] [Nonempty X] [Faithful X] [Faithful Y] [Zero Y] (C : Set (X → Y)) {k : ℕ}
    (many : k * Fintype.card X ≤ M) (rare : Fintype.card X * 2 ≤ 2 ^ k) :
    ¬HardToLearn C M (M * (M * (2 * len X + 2 * len Y + 3) + 1 + 3 * len Y)) := by
  intro hard
  have sample (i : Fin M) : IsProj fun z : (Fin M → X × Y) × X => z.1 i := (IsProj.apply i).comp IsProj.id.fst
  obtain ⟨A, size, finds⟩ := Decides.select (good := fun (z : (Fin M → X × Y) × X) y => ∃ j, (z.1 j).1 = z.2 ∧ (z.1 j).2 = y)
    (candidate := fun i z => (z.1 i).2)
    (fun i => .any fun j => .connective And (.eq (wires _ (sample j).fst) (wires _ IsProj.id.snd))
      (.eq (wires _ (sample j).snd) (wires _ (sample i).snd)))
    fun i => wires _ (sample i).snd
  obtain ⟨f, -, fails⟩ := hard A (size.mono (le_of_eq (by rw [Fintype.card_fin]; ring)))
  have missed : ((unif (Fin M → X)).pr fun x => ∃ v, ∀ i, ¬x i = v) ≤ Fintype.card X * (1 / 2 ^ k : ℝ) :=
    Law.pr_exists_le_card_mul_const _ fun v => by
      rw [pr_unif_forall fun x => ¬x = v, Law.pr_not, pr_unif_eq, Fintype.card_fin]
      exact never_happens_le Fintype.card_pos many
  have small : Fintype.card X * (1 / 2 ^ k : ℝ) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos, one_mul]
    exact_mod_cast rare
  have right : ((unif (Fin M → X)).pr fun x => ¬∃ v, ∀ i, ¬x i = v) ≤
      (samples f M).pr fun data => ∀ x, A (data, x) = f x := by
    rw [pr_samples]
    refine Law.pr_mono _ fun x all v => ?_
    obtain ⟨i, seen⟩ := not_forall_not.1 (not_exists.1 all v)
    obtain ⟨j, input, output⟩ := finds (fun i => (x i, f (x i)), v) ⟨i, i, seen, rfl⟩
    exact output.symm.trans (congrArg f input)
  rw [Law.pr_not] at right
  linarith

end

/-- The class of the MAC has two members, so it cannot be learned without samples. -/
theorem pmac_hard_without_samples (pos : 1 ≤ w) : HardToLearn {pmac S g | (S : Fin K → Table w) (g : Table w)} 0 Z :=
  hardToLearn_without_samples ⟨_, ⟨0, fun _ => 0, rfl⟩, _, ⟨0, fun _ => 1, rfl⟩, fun same => by
    simpa [pmac] using congrFun₂ same 0 ⟨0, pos⟩⟩

/-- So learning is easy for `ρ ≥ k + 1` when there are `N ^ k` inputs. -/
theorem not_polynomiallyHard_of_many_samples {X Y : ℕ → Type} [∀ w, Bits (X w)] [∀ w, Bits (Y w)] [∀ w, Fintype (X w)]
    [∀ w, Nonempty (X w)] [∀ w, Faithful (X w)] [∀ w, Faithful (Y w)] [∀ w, Zero (Y w)] (C : ∀ w, Set (X w → Y w)) {k : ℕ} {ρ : ℝ}
    (inputs : ∀ w, Fintype.card (X w) = N w ^ k) (short : PolyInN fun w => len (X w)) (short' : PolyInN fun w => len (Y w))
    (many : k + 1 ≤ ρ) : ¬PolynomiallyHard (fun w => HardToLearn (C w)) ρ := by
  intro hard
  have few := PolyInN.floor_rpow ρ
  obtain ⟨c, bound⟩ : PolyInN fun w => ⌊(N w : ℝ) ^ ρ⌋₊ *
    (⌊(N w : ℝ) ^ ρ⌋₊ * (2 * len (X w) + 2 * len (Y w) + 3) + 1 + 3 * len (Y w)) := by poly_in_N
  have rare : ∀ᶠ x : ℕ in atTop, x ^ k * 2 ≤ 2 ^ x := by growth
  obtain ⟨w, ⟨hard, rare⟩, pos⟩ := (((hard c).and (for_large_N rare)).and (eventually_ge_atTop 1)).exists
  refine not_hardToLearn_of_many_samples _ (k := N w) ?_ (inputs w ▸ rare) fun A small => hard A (small.mono (bound w pos))
  rw [inputs, ← pow_succ']
  exact (floor_N_rpow_natCast w _).ge.trans (floor_N_rpow_mono w (by exact_mod_cast many))

/-- The assumption on the MAC can be false, and is so for `ρ ≥ K + 2`. -/
theorem pmac_not_hard_with_many_samples {ρ : ℝ} (many : K + 2 ≤ ρ) :
    ¬PolynomiallyHard (fun w => HardToLearn {pmac S g | (S : Fin K → Table w) (g : Table w)}) ρ :=
  not_polynomiallyHard_of_many_samples _ (k := K + 1) (fun _ => Cipher.card_column _ _) (by poly_in_N) (by poly_in_N)
    (by push_cast; linarith)

/-- The same argument refutes the assumption of Definition 9.1(b) for `ρ ≥ K ^ 2 + 1`. -/
theorem _root_.SecretSBoxes.Cipher.codebook_not_hard_with_many_plaintexts {ρ : ℝ} (many : K ^ 2 + 1 ≤ ρ) :
    ¬PolynomiallyHard (Cipher.CodebookIsHard K) ρ := fun hard =>
  not_polynomiallyHard_of_many_samples (fun w => {f | ∃ Λ S, Cipher.encrypt (K := K) (w := w) Λ S = f}) (k := K ^ 2)
    (fun w => by simp only [Fintype.card_fun (β := Column K w), Cipher.card_column, Fintype.card_fin, ← pow_mul, sq, mul_assoc])
    (by poly_in_N) (by poly_in_N) (by exact_mod_cast many) fun c => (hard c).mono fun _ hard A small =>
      let ⟨Λ, S, _, fails⟩ := hard A small
      ⟨_, ⟨Λ, S, rfl⟩, fails⟩

end SecretSBoxes.OtherConstructions
