import LpnToLwe.Relation.Tape

/-!
# The machine recomputes its own first mask

The first mask is a sum over the `d ^ g` nodes of the initial tape, and the tables that determine them are outputs
of the generator. The machine goes through the words of the tape. At each of them it splits into `d` threads, and each
thread runs the generator to find one node. At the end the threads hold exactly the nodes of the initial tape, and we
give them the masks of the initial state. So the columns of the whole run cancel, up to any vector `z` that we choose to
subtract from the last masks.

The paper's machine empties its tape in a last pass. Here the last masks just ignore the tape and divide by the number
of its nodes, which is odd.
-/

noncomputable section
namespace LpnToLwe.Relation
open Complexity Cryptography Finset

variable {R G Col Pub : Type} [CommRing R] [AddCommGroup G] [Module R G] {d b g T : ℕ} [NeZero d]
  (μ : ℕ → Fin d × Str b → Fin d → Masks (Str b × Str b) G d b) (c : R) (z : G)

/-- At the word `m` and the node `a`, the machine splits into one thread for each `l`. -/
def split (m : ℕ) (a x : Fin d × Str b) : G := ∑ l, μ m a l 0 true 0 (0, false) 0 x

variable (g) in
/-- The mask of a thread that has treated `m` words and holds the node `a`. Here `c` is the inverse of `d ^ g`. -/
def thread (m : ℕ) (a x : Fin d × Str b) : G := if m < g then split μ m a x else c • (split μ 0 0 a - c • z)

variable {μ c z} [NeZero g] [NeZero T] {key : Tables d (Str b)} {pub : Pub → F2} {col : Col → G}
  {rules : ℕ → Fin d × Str b → Fin d → ℕ → Rule (Str b × Str b) (Fin g × Fin b) Pub}

/-- If the subroutines compute the keys in the tables of the initial tape `σ₀`, and keep the memory `Intact`, then `z`
is a sum of few columns. -/
theorem cycle (inverse : (d : R) ^ g * c = 1)
    (columns : ∀ m < g, ∀ a l,
      HasColumns T (μ m a l) (fun k => thread g μ c z (m + 1) (l, k.2)) key (rules m a l) pub col (g * (2 * T)))
    {σ₀ : Fin g × Fin b → F2} {Intact : (Fin g × Fin b → F2) → Prop} (start : Intact σ₀)
    (computes : ∀ m < g, ∀ a l σ, Intact σ → ∃ v σ', Intact σ' ∧
      Rule.run (rules m a l) pub (0, σ) T = ((v, key 0 (words σ₀ m) a l), σ')) :
    Leads col (2 * T * (g * d ^ g) ^ 2) z 0 := by
  set n := T * (g * d ^ g + g * d ^ g)
  let value (m a σ) := stack key (m * (2 * T)) (words (g := g) σ) g (thread g μ c z m a)
  -- After `m` words, the threads hold the nodes of the stack of these words.
  have threads (m) (hm : m ≤ g) (f : Fin d × Str b → G) (k : ℕ)
      (rest : ∀ a σ, Intact σ → Leads col k (value m a σ) (f a)) :
      Leads col (d ^ m * (k + m * n)) (value 0 0 σ₀) (stack key 0 (words σ₀) m f) := by
    induction m generalizing f k with
    | zero => simpa [stack] using rest 0 σ₀ start
    | succ m ih =>
      refine (ih (by omega) (pull key 0 (words σ₀ m) f) (#(univ : Finset (Fin d)) * (n + k)) fun a σ intact => ?_).le ?_
      · simp only [value]
        rw [show thread g μ c z m a = fun x => ∑ l, μ m a l 0 true 0 (0, false) 0 x from funext fun _ => ite_eq_left hm,
          stack_sum]
        refine Leads.sum _ fun l _ => ?_
        obtain ⟨v, σ', intact', runs⟩ := computes m hm a l σ intact
        have run := (columns m hm a l).run (age := m * (2 * T)) (by rw [← Nat.succ_mul]; gcongr) (0, σ)
        rw [runs, ← Nat.succ_mul m, show before T _ _ 0 _ = _ from funext fun _ => ite_eq_left (NeZero.pos T)] at run
        exact run.trans (rest _ σ' intact')
      · calc _ ≤ d ^ m * (d * (n + k) + d * (m * n)) := by
              rw [card_univ, Fintype.card_fin]; gcongr _ * (_ + ?_); exact Nat.le_mul_of_pos_left _ (NeZero.pos d)
          _ = _ := by ring
  have cancel (x : G) : d ^ g • c • x = x := by
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_pow, inverse, one_smul]
  have all := threads g le_rfl (fun a => split μ 0 0 a - c • z) 0 fun a σ _ => .of_eq <| by
    simp only [value]
    rw [show thread g μ c z g a = _ from funext fun _ => ite_eq_right (lt_irrefl g), stack_const, cancel]
  refine (all.le (le_of_eq (by simp only [n]; ring))).congr ?_
  simp only [value, stack_sub, stack_const, cancel, zero_mul,
    show thread g μ c z 0 0 = split μ 0 0 from funext fun _ => ite_eq_left (NeZero.pos g)]
  abel

end LpnToLwe.Relation
