import Shared.Complexity.Math.Sizes
import Shared.Cryptography.Noise.Circuits
import Shared.Probability.RandomLinear
import WeightedVote.Tree.Hashing
import WeightedVote.Tree.Tables

/-!
# One tree

A tree is a pseudorandom table that is read at a secret linear hash. So it is secure against attackers that are much smaller
than its table, if the weak function is secure against attackers that are somewhat larger.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography Function

variable {N l h k M S B : ℕ} {f : Str k → Str M → F2}

/-- The indices at which the leaves read their tables. -/
def leafIndices (A : Str h → Fin l → Str N) (x : Str N) : Str h → Str l := fun v i => x ⬝ᵥ A v i

theorem isUniversalHash_leafIndices : (law (leafIndices (N := N) (l := l) (h := h))).IsUniversalHash := by
  refine isUniversalHash_of_law_sub fun x y ne => ?_
  have parity : (law fun a : Str N => (x - y) ⬝ᵥ a) = unif F2 := law_dotProduct (F := F2) (sub_ne_zero.2 ne)
  rw [← law_pi_unif fun _ : Str h => law_pi_unif fun _ : Fin l => parity]
  exact law_congr fun A => funext₂ fun v i => (sub_dotProduct x y (A v i)).symm

theorem hasCirc_leafIndices (A : Str h → Fin l → Str N) : HasCirc (leafIndices A) (2 ^ h * (l * (2 * N))) :=
  (HasCirc.pi_const (f := leafIndices A) fun v => .pi_const fun i =>
    ringCirc_F2.dotProduct (IsProj.id.hasCirc (s := 0)) ((IsProj.const (A v i)).hasCirc (s := 0))).mono (by simp)

theorem hasCirc_root {X Y : Type} [Bits X] [Bits Y] {op : Y → Y → Y} {y : X → Str h → Y} {c : ℕ}
    (node : HasCirc (fun p : Y × Y => op p.1 p.2) c) (leaf : ∀ v, HasCirc (y · v) c) :
    HasCirc (fun x => root op h (y x)) (2 ^ h * 2 ^ h * c) := by
  induction h with
  | zero => exact (leaf 0).mono (by simp)
  | succ h ih =>
    refine (node.comp₂ (ih fun v => leaf (Fin.snoc v 0)) (ih fun v => leaf (Fin.snoc v 1))).mono ?_
    have : c ≤ 2 ^ h * 2 ^ h * c := Nat.le_mul_of_pos_left c (by positivity)
    have : 2 ^ (h + 1) * 2 ^ (h + 1) * c = 4 * (2 ^ h * 2 ^ h * c) := by ring
    omega

variable [NeZero M]

/-- With its key built in, a tree has a circuit of polynomial size. -/
theorem hasCirc_oneTree (key : TreeKey N l h (k + M)) (circ : HasCirc (uncurry f) B) (two : 2 ≤ B) (hN : N ≤ B)
    (hl : 2 ^ l ≤ B) (hh : 2 ^ h ≤ B) (hn : k + M ≤ B) : HasCirc (oneTree f key) (B ^ 8) := by
  have : l ≤ B := Nat.lt_two_pow_self.le.trans hl
  have leaf (v : Str h) : HasCirc (fun x => key.2 v (leafIndices key.1 x v)) (B ^ 6) := by
    refine ((HasCirc.table (key.2 v)).comp ((IsProj.apply v).comp_circ (hasCirc_leafIndices key.1))).mono ?_
    simp only [len_fun, len_F2, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    monomial_bound two
  have tree := hasCirc_root (y := fun x v => key.2 v (leafIndices key.1 x v))
    ((hasCirc_allPairs circ).mono (t := B ^ 6) (by monomial_bound two)) leaf
  exact (IsProj.comp_circ (g := fun e : Entry (k + M) => e 0 0) (by fun_prop) tree).mono (by monomial_bound two)

/-- **One tree is secure against attackers of the right size.** Its table has `W` entries. The attacker must be too small
to make two queries collide, and the weak function must withstand a reduction that handles the whole table. -/
theorem prf_oneTree {W : ℕ} (entries : (2 ^ l) ^ 2 ^ h = W) (tall : S ^ 4 ≤ W)
    (weak : ∀ q ≤ W ^ 9, Pseudorandom ((law f).bind (examples q)) (W ^ 9) (1 / (W ^ 9 : ℕ)))
    (circ : HasCirc (uncurry f) S) (two : 2 ≤ S) (hN : N ≤ S) (hn : k + M ≤ S) (hl : 0 < l) :
    PRF (oneTree (N := N) (l := l) (h := h) f) S (1 / S) := by
  -- Everything is at most `W`.
  have hS : S ≤ W := (Nat.le_self_pow (by omega) S).trans tall
  have index : 2 ^ h * l ≤ W := by rw [← entries, ← pow_mul, mul_comm]; exact Nat.lt_two_pow_self.le
  have leaves : 2 ^ h ≤ W := (Nat.le_mul_of_pos_right _ hl).trans index
  have : l ≤ W := (Nat.le_mul_of_pos_left _ h.two_pow_pos).trans index
  have : h ≤ W := Nat.lt_two_pow_self.le.trans leaves
  obtain ⟨hW, _, _⟩ : 2 ≤ W ∧ N ≤ W ∧ k + M ≤ W := by omega
  have card : Fintype.card (Str h → Str l) = W := by simpa using entries
  -- The table at the root is pseudorandom, and so is the table of the first bits of its entries.
  have table := pseudorandom_rootTable (I := Str l) (h := h) (Q := W * W) (S := 6 * W ^ 3)
    (fun q hq => weak q (hq.trans (by monomial_bound hW))) circ (by simpa [entries] using Nat.mul_le_mul_left W ‹k + M ≤ W›)
    (by monomial_bound hW)
  have head (Z : Type) [Finite Z] [Nonempty Z] : (law fun z : Fin (k + M) → Z => z 0) = unif Z := law_apply _
  have first : (law fun e : Entry (k + M) => e 0 0) = unif F2 := (law_comp (head (Str (k + M))) (· 0)).trans (head F2)
  have bits := table.map_proj (f := fun G u => G u 0 0) (by fun_prop) (law_pi_unif fun _ => first)
  rw [law_map] at bits
  refine (prf_of_table (S := S) bits (isUniversalHash_leafIndices (N := N)) hasCirc_leafIndices ?_).mono le_rfl ?_
  · rw [card, show len (Str h → Str l) = 2 ^ h * l by simp, ← mul_assoc]
    calc _ ≤ W * (W * (2 * W) + W * (W + W) + W * W) := by gcongr; exact Nat.mul_pos (by omega) (by omega)
      _ = 5 * W ^ 3 := by ring
      _ ≤ _ := by omega
  -- The nodes and the collisions each contribute at most `1 / 2S`.
  have pos : (0 : ℝ) < S := by exact_mod_cast two_pos.trans_le two
  have posW : (0 : ℝ) < W := by exact_mod_cast two_pos.trans_le hW
  have nodes : (2 ^ h * (W * W) / W ^ 9 : ℝ) ≤ 1 / (2 * S) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (by monomial_bound hW : 2 ^ h * (W * W) * (2 * S) ≤ W ^ 9)
  have collisions : (S ^ 2 / W : ℝ) ≤ 1 / (2 * S) := by
    rw [div_le_div_iff₀ posW (by positivity), one_mul]
    exact_mod_cast le_trans (by monomial_bound two : S ^ 2 * (2 * S) ≤ S ^ 4) tall
  have : (0 : ℝ) ≤ W * W / W ^ 9 := by positivity
  calc _ = (2 ^ h * (W * W) / W ^ 9 - W * W / W ^ 9 + S ^ 2 / W : ℝ) := by rw [card]; push_cast; ring
    _ ≤ 1 / (2 * S) + 1 / (2 * S) := by linarith
    _ = 1 / S := by ring

end WeightedVote
