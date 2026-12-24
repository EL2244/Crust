import ArbitraryGates.Moves.Tools
import Shared.LinearAlgebra.Binomial

/-! # Short words (Lemma 10.3)

An address consists of digits of `b` bits, and the *butterfly network* corrects one digit in each stage. A stage
permutes the groups of positions that differ only in this digit, so it takes one pass. Labels are *routable* if no two
items meet on the way. That is rare, but only by a factor 4 for each position and stage.

We define the network by recursion. After the first stage, the positions with the same digit form a smaller network.

The paper moves words in both directions. We need only the way back, in which each position reads the word at its
label. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {A A' D ω : Type} {G L N b c d k p : ℕ}

namespace Butterfly

/-! ## The routable labels -/

/-- An address `A'` consists of a rest `A` and a digit `D`. First `σ` permutes the digits within each group, and then
`ρ` changes the rest. -/
def stage (split : A' ≃ A × D) (σ : A → Equiv.Perm D) (ρ : D → A → A) (i : A') : A' :=
  let digit := σ (split i).1 (split i).2
  split.symm (ρ digit (split i).1, digit)

/-- Each item has only one way to its label, so the labels determine the whole setting of the network. -/
theorem stage_injective (split : A' ≃ A × D) : Injective (uncurry (stage split)) := by
  rintro ⟨σ, ρ⟩ ⟨σ', ρ'⟩ same
  replace same (u : A) (digit : D) : ρ (σ u digit) u = ρ' (σ' u digit) u ∧ σ u digit = σ' u digit := by
    simpa [stage] using congrFun same (split.symm (u, digit))
  obtain rfl : σ = σ' := funext fun u => Equiv.ext fun digit => (same u digit).2
  exact congrArg _ (funext fun digit => funext fun u => by simpa using (same u ((σ u).symm digit)).1)

section
variable [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] {split : A' ≃ A × D} {S : Finset (A → A)}

/-- The labels that are reached by any first stage, followed by labels from `S` in each of the smaller networks. -/
def extend (split : A' ≃ A × D) (S : Finset (A → A)) : Finset (A' → A') :=
  (univ ×ˢ Fintype.piFinset fun _ => S).map ⟨_, stage_injective split⟩

theorem stage_mem_extend {σ : A → Equiv.Perm D} {ρ : D → A → A} :
    stage split σ ρ ∈ extend split S ↔ ∀ digit, ρ digit ∈ S :=
  (mem_map' ⟨_, stage_injective split⟩ (a := (σ, ρ))).trans (by simp)

theorem exists_stage {a : A' → A'} (mem : a ∈ extend split S) : ∃ σ ρ, a = stage split σ ρ := by
  obtain ⟨⟨σ, ρ⟩, -, rfl⟩ := mem_map.1 mem
  exact ⟨σ, ρ, rfl⟩

theorem injective_of_mem_extend (smaller : ∀ ρ ∈ S, Injective ρ) {a : A' → A'} (mem : a ∈ extend split S) :
    Injective a := by
  obtain ⟨σ, ρ, rfl⟩ := exists_stage mem
  intro i j same
  obtain ⟨rests, digits⟩ := Prod.mk.inj (split.symm.injective same)
  rw [digits] at rests
  have group := smaller _ (stage_mem_extend.1 mem _) rests
  rw [group] at digits
  exact split.injective (Prod.ext group ((σ _).injective digits))

/-- A group of `m` places has at least (m/4)ᵐ permutations. So a stage costs a factor 4 for each position. -/
theorem card_extend (smaller : Fintype.card A ^ Fintype.card A ≤ 2 ^ (2 * k * Fintype.card A) * S.card) :
    let n := Fintype.card A * Fintype.card D
    n ^ n ≤ 2 ^ (2 * (k + 1) * n) * (extend split S).card := by
  simp only [extend, card_map, card_product, card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_piFinset,
    prod_const]
  generalize Fintype.card A = a at smaller
  generalize Fintype.card D = m
  have group : m ^ m ≤ (2 ^ 2) ^ m * m.factorial :=
    (Nat.pow_self_le_three_pow_mul_factorial m).trans (by gcongr; omega)
  calc (a * m) ^ (a * m) = (m ^ m) ^ a * (a ^ a) ^ m := by ring
    _ ≤ ((2 ^ 2) ^ m * m.factorial) ^ a * (2 ^ (2 * k * a) * S.card) ^ m := by gcongr
    _ = _ := by rw [← pow_mul 2]; ring

end

/-- Takes one digit off an address. -/
def splitDigit (b k : ℕ) : Word ((k + 1) * b) ≃ Word (k * b) × Word b := recodeEquiv (by lengths; ring)

/-- The labels that get through the network of `k` stages. -/
def routable (b : ℕ) : ∀ k, Finset (Word (k * b) → Word (k * b))
  | 0 => {id}
  | k + 1 => extend (splitDigit b k) (routable b k)

/-- Routable labels form a permutation. -/
theorem injective_of_routable : ∀ k, ∀ a ∈ routable b k, Injective a
  | 0 => by simpa [routable] using injective_id
  | k + 1 => fun _ => injective_of_mem_extend (injective_of_routable k)

/-- Of the nⁿ ways to label n positions, at least a 4^(-kn) fraction is routable. -/
theorem card_routable : ∀ k, (2 ^ (k * b)) ^ 2 ^ (k * b) ≤ 2 ^ (2 * k * 2 ^ (k * b)) * (routable b k).card
  | 0 => by simp [routable]
  | k + 1 => by
    have step := card_extend (split := splitDigit b k) (S := routable b k) (k := k) (by lengths; exact card_routable k)
    simpa only [card_word, ← pow_add, ← Nat.succ_mul k b, routable] using step

/-! ## Reading the word at the label -/

/-- The label of the position with the given digit in the group `u`, as its rest and its digit. -/
def labelAt (split : A' ≃ A × D) (a : A' → A') (u : A) (digit : D) : A × D := split (a (split.symm (u, digit)))

/-- The first pass has accepted the labels `a`. Each request has moved to the digit of its label, where `y` holds the
rest of this label and the digit from which the request came. -/
def FirstPass (split : A' ≃ A × D) (a : A' → A') (y : A → D → A × D) : Prop :=
  ∀ u, Bijective (fun digit => (labelAt split a u digit).2) ∧
    ∀ digit, y u (labelAt split a u digit).2 = ((labelAt split a u digit).1, digit)

/-- At the cost `c`, each position can read the word at its label. Labels outside `S` are rejected. -/
def CanRead [Strings A] (O : Oracle) (N : ℕ) (S : Finset (A → A)) (ω : Type) [Strings ω] (c : ℕ) : Prop :=
  Solves O N (fun x : (A → A) × (A → ω) => x.1 ∈ S) (fun x y => x.1 ∈ S ∧ y = fun i => x.2 (x.1 i)) c

variable [Fintype A] [DecidableEq A] {S : Finset (A → A)}

/-- After the first pass, it is up to the smaller networks whether the labels are routable. -/
theorem FirstPass.mem_extend [Fintype D] [DecidableEq D] {split : A' ≃ A × D} {a : A' → A'} {y : A → D → A × D}
    (first : FirstPass split a y) : a ∈ extend split S ↔ ∀ digit, (fun u => (y u digit).1) ∈ S := by
  rw [← stage_mem_extend (split := split) (σ := fun u => .ofBijective _ (first u).1)]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  simp only [stage, Equiv.ofBijective_apply, (first _).2]
  simp [labelAt]

variable [Strings A] [Strings A'] [Fintype A'] [Strings ω]

/-- One more stage takes two passes. The first sends the requests on their way, the smaller networks fetch the words,
and the second pass returns each word to the digit from which its request came. -/
theorem CanRead.extend (smaller : CanRead O (N * 2 ^ b) S ω c) (R : Router O G L b d p) (split : A' ≃ A × Word b)
    (wiring : HasCirc (fun i => split i) 0) (batch : G ∣ N * Fintype.card A) (labels : len A + b ≤ L * b)
    (words : len ω ≤ 4 * (L * b)) :
    CanRead O N (extend split S) ω (2 ^ b * c + 50 * (Fintype.card A * (2 ^ b * p))) := by
  have there := ((R.permute (A × Word b) (by lengths; omega)).each A batch).start (s := 0)
    (fun (x : (A' → A') × (A' → ω)) u =>
      (fun digit => (labelAt split x.1 u digit).2, fun digit => ((labelAt split x.1 u digit).1, digit)))
    (by unfold labelAt; gates)
  have fetched := there.also (s := 0) (Solves.each smaller (Word b) (by simp))
    fun z digit => (fun u => (z.2 u digit).1, fun u => z.1.2 (split.symm (u, digit)))
  have back := fetched.next (s := 0) ((R.permute ω (by omega)).each A batch)
    fun z u => (fun digit => (z.2.1 u digit).2, fun digit => z.2.2 digit u)
  refine back.output (s := 0) (fun z i => z.2 (split i).1 (split i).2) ?right ?accepts (by gates) ?cheap
  case right =>
    rintro ⟨a, X⟩ result ⟨⟨y, z⟩, ⟨first, middle⟩, last⟩
    refine ⟨(FirstPass.mem_extend first).2 fun digit => (middle digit).1, funext fun i => ?_⟩
    have sent := (first (split i).1).2 (split i).2
    have returned := (last (split i).1).2 (split (a i)).2
    simp only [labelAt, Prod.mk.eta, Equiv.symm_apply_apply] at sent middle
    simpa [sent, (middle _).2] using returned
  case accepts =>
    rintro ⟨a, X⟩ mem
    refine ⟨⟨fun u => ?_, fun y first => (FirstPass.mem_extend first).1 mem⟩, fun z ⟨first, _⟩ u => ?_⟩
    · obtain ⟨σ, ρ, (rfl : a = _)⟩ := exists_stage mem
      simpa [labelAt, stage] using (σ u).bijective
    · exact Finite.surjective_iff_bijective.1 fun digit => ⟨_, congrArg Prod.snd ((first u).2 digit)⟩
  case cheap =>
    have positions : Fintype.card A' = Fintype.card A * 2 ^ b := by simpa using Fintype.card_congr split
    have wires : 3 * (len (A → Word b → A × Word b) + len (Word b → A → ω)) + 3 * len (A' → ω) + 8 ≤
      48 * (Fintype.card A * (2 ^ b * p)) := by cost [R.pos, show L * b ≤ p by linarith [R.words]]
    rw [card_word]
    omega

/-- Each stage costs a constant number of passes. -/
theorem canRead_routable (R : Router O G L b d p) (base : 0 < L) (words : len ω ≤ 4 * (L * b)) (stages : k ≤ L)
    (batch : G * 2 ^ b ∣ N * 2 ^ (k * b)) : CanRead O N (routable b k) ω ((k + 1) * (50 * (2 ^ (k * b) * p))) := by
  induction k generalizing N with
  | zero =>
    have only (a : Word (0 * b) → Word (0 * b)) : a = id := funext fun _ => funext fun i => absurd i.2 (by omega)
    have : 0 < L * b := Nat.mul_pos base R.pos
    refine ((Solves.of_gates (s := 0) fun x : _ × (Word (0 * b) → ω) => x.2).weaken ?_ fun _ _ => trivial).le
      (by cost [show L * b ≤ p by linarith [R.words]])
    rintro ⟨a, X⟩ _ rfl
    simp [only a, routable]
  | succ k ih =>
    have size : 2 ^ ((k + 1) * b) = 2 ^ (k * b) * 2 ^ b := by ring
    rw [size, ← mul_assoc] at batch
    have smaller := ih (N := N * 2 ^ b) (by omega) (by rwa [mul_right_comm])
    refine Solves.le (smaller.extend R _ (Circ.recode Circ.id) ?_ ?_ words) (le_of_eq (by rw [card_word, size]; ring))
    · rw [card_word]
      exact Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos b) batch
    · rw [len_word, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right b stages

end Butterfly

open Butterfly in
/-- **Lemma 10.3.** In an array of M positions, at least a 2^(-2LM) fraction of the labels is routable. With O(L)
passes, each position reads the short word at its label, and labels that are not routable are rejected. -/
theorem Router.butterfly (R : Router O G L b d p) (batch : G ∣ N * 2 ^ (L * b - b)) :
    ∃ Routable : (Word (L * b) → Word (L * b)) → Prop, (∀ a, Routable a → Bijective a) ∧
      1 / 2 ^ (2 * L * 2 ^ (L * b)) ≤ (unif _).pr Routable ∧
      ∀ (ω : Type) [Strings ω], len ω ≤ 4 * (L * b) →
        Solves O N (fun x : (Word (L * b) → Word (L * b)) × (Word (L * b) → ω) => Routable x.1)
          (fun x y => Routable x.1 ∧ y = fun i => x.2 (x.1 i)) (10 ^ 3 * (2 ^ (L * b) * (L * p))) := by
  have base := R.base_pos
  have longer : b ≤ L * b := Nat.le_mul_of_pos_left b base
  refine ⟨(· ∈ routable b L), fun a mem => Finite.injective_iff_bijective.1 (injective_of_routable L a mem), ?_,
    fun ω _ words => Solves.le (canRead_routable R base words le_rfl ?_) (by cost [R.pos, R.words])⟩
  · rw [pr_unif_mem, Fintype.card_fun, card_word, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      mul_comm (_ : ℝ)]
    exact_mod_cast card_routable L
  · rw [← Nat.sub_add_cancel longer, pow_add, ← mul_assoc]
    exact Nat.mul_dvd_mul_right batch _

end ArbitraryGates
