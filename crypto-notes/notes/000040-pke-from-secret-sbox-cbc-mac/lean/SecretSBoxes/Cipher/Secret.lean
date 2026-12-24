import SecretSBoxes.Cipher.Examples
import SecretSBoxes.Cipher.Reconstruction
import SecretSBoxes.Exponents

/-!
# The changes that cancel give away the cipher (Proposition 9.8)

With the changes that cancel and `N ^ 3` samples, a circuit evaluates the function of every middle S-box. It can then encrypt
any block: each column of the ciphertext is the only one that satisfies its `K` links, and the circuit tries all columns.
-/

set_option synthInstance.maxSize 4096
noncomputable section
namespace SecretSBoxes.Cipher
open Complexity Filter Fintype
variable {n w : ℕ}

/-- A middle S-box, a word of one of its sums, and values for the first word of that sum and for this one. -/
abbrev Question (n w : ℕ) : Type := MiddleBox n × Others n × Word w × Word w

/-- The secret answers each question with the first word that cancels the change to zero. -/
def FullKey.secret (κ : FullKey n w) (q : Question n w) : Word w := (κ.link q.1).cancelling q.2.1 q.2.2

/-- An answer to each question, and a few samples. -/
abbrev Knowledge (n w : ℕ) : Type := (Question n w → Word w) × Data (n + 2) w (N w ^ 3)

/-- The function of the middle S-box `l`, reconstructed from this knowledge. -/
def evaluate (l : MiddleBox n) (known : Knowledge n w) (p : Point (Others n) w) : Word w :=
  reconstruct Sum.isRight (fun j e => known.1 (l, j, e)) (fun i => asExample l (known.2 i)) p

theorem evaluate_circuit : ∃ s : ℕ → ℕ, (∀ n w (l : MiddleBox n), 2 * n + 2 ≤ w →
    HasCirc (fun z : Knowledge n w × Point (Others n) w => evaluate l z.1 z.2) (s w)) ∧ PolyInN s := by
  obtain ⟨s, circuit, poly⟩ := reconstruct_circuit
  refine ⟨s, fun n w l large => ?_, poly⟩
  have known := (IsProj.id (α := Knowledge n w × Point (Others n) w)).fst
  have answers := IsProj.pi fun j : Others n => .pi fun e : Word w × Word w => (IsProj.apply (l, j, e)).comp known.fst
  have examples := IsProj.pi fun i => (asExample_isProj l).comp ((IsProj.apply i).comp known.snd)
  exact ((circuit w (Others n) Sum.isRight (by rw [card_sum, card_fin, card_fin]; omega)).comp_proj
    (answers.prodMk (examples.prodMk IsProj.id.snd))).congr fun _ => rfl

/-- Together with the secret, these samples determine the functions of all the middle S-boxes. -/
def FullKey.Sufficient (κ : FullKey n w) (data : Data (n + 2) w (N w ^ 3)) : Prop :=
  ∀ l p, evaluate l (κ.secret, data) p = (κ.link l).eval p

theorem samples_are_sufficient (n : ℕ) : ∀ᶠ w in atTop, ∀ κ : FullKey n w,
    ((samples κ.cipher (N w ^ 3)).pr fun data => ¬κ.Sufficient data) ≤ 1 / 16 := by
  have rare : ∀ᶠ x : ℕ in atTop, (x : ℝ) * ((x : ℝ) ^ 2 * (1 / 2 ^ x)) ≤ 1 / 16 := by growth
  filter_upwards [for_large_N rare, for_large_N (eventually_ge_atTop (card (MiddleBox n)))] with w rare few κ
  have each (l : MiddleBox n) := (κ.link l).reconstruct_fails_rarely
  simp only [← samples_as_examples, Law.pr_map, Nat.cast_pow (N w)] at each
  exact (Law.pr_mono _ fun _ => not_forall.1).trans <| (Law.pr_exists_le_card_mul_const _ each).trans <|
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 few) (by positivity)).trans rare

/-- Encrypt a block by searching for the columns that satisfy their links. -/
def imitate (known : Knowledge n w) (x : Block (n + 2) w) : Block (n + 2) w := fun k j =>
  pick (fun b : Column (n + 2) w => ∀ i, evaluate (k, i) known (point (shiftRows x (k + i)) b) = b 0) fun b => b j

theorem FullKey.Sufficient.imitate_eq {κ : FullKey n w} {data} (sufficient : κ.Sufficient data) (x : Block (n + 2) w) :
    imitate (κ.secret, data) x = κ.cipher x := funext₂ fun k j => by
  have only (b : Column (n + 2) w) :
      (∀ i, evaluate (k, i) (κ.secret, data) (point (shiftRows x (k + i)) b) = b 0) ↔ κ.cipher x k = b :=
    (forall_congr' fun i => by rw [sufficient, κ.link_iff]).trans (column_eq_iff κ.mixing κ.key x k b).symm
  exact pick_eq ⟨_, (only _).2 rfl⟩ fun b passes => congrFun ((only b).1 passes).symm j

theorem imitate_circuit (n : ℕ) : ∃ s : ℕ → ℕ,
    (∀ w ≥ 2 * n + 2, HasCirc (fun z : Knowledge n w × Block (n + 2) w => imitate z.1 z.2) (s w)) ∧ PolyInN s := by
  obtain ⟨s, evaluates, _⟩ := evaluate_circuit
  have test w (large : w ≥ 2 * n + 2) (k i : Fin (n + 2)) (b : Column (n + 2) w) :
      Decides (fun z : Knowledge n w × Block (n + 2) w => evaluate (k, i) z.1 (point (shiftRows z.2 (k + i)) b) = b 0)
        (s w + 0 + 2 * len (Word w)) :=
    have diagonal : IsProj fun z : Knowledge n w × Block (n + 2) w => shiftRows z.2 (k + i) :=
      (diagonal_isProj _).comp IsProj.id.snd
    have value := (evaluates n w (k, i) large).comp_proj (IsProj.id.fst.prodMk (point_isProj diagonal (.const b)))
    .eq value (IsProj.const _).hasCirc
  have all w large := HasCirc.pi_const fun k => HasCirc.pi_const fun j : Fin (n + 2) =>
    pick_circuit (fun b => .all fun i => test w large k i b) (fun b _ => b j) fun _ => .const _
  exact ⟨_, all, by poly_in_N⟩

end SecretSBoxes.Cipher
