import LossyFunctions.Permutable.Sampler
import LossyFunctions.Permutable.Security
import LossyFunctions.Permutable.Time
import Shared.Cryptography.OneWay.Flatten

/-!
# A generator gives a permutable family

These are Theorems 48 and 51 of Shmueli and Zhandry, which the paper cites. The permutation is a sequence of merges
(`Dealing`), and a merge is a pseudorandom path that is built by halving (`Paths`, `Sampler`). `Keys` has the
construction. Its security (`Security`) comes down to a symmetry of truly random paths (`Symmetry`).

The idea is theirs. The sampler and the layout of the keys are chosen to make the proof short.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Shared

set_option synthInstance.maxSize 1000

namespace Permutable
variable (S : MidpointSampler) {G : ∀ k, Str k → Str k × Str k} (fast : Efficient G)

/-- The family, with any efficient way of writing a permuted key as a string. -/
def family {l : ℕ → ℕ} (code : ∀ k, PermutedKey k ≃ Str (l k)) (write : Efficient fun k key => code k key)
    (read : Efficient fun k z => (code k).symm z) : PermutableFamily where
  perm k m key := (areMerges S (G k) m (forest (G k) key)).perm
  length k _ := l k
  permute k m c p := code k (permutedKey S (G k) m c (number p.2.1) (forest (G k) p.1))
  eval k m p := shuffle (permutedMerges S (G k) m ((code k).symm p.1)) p.2
  evalInverse k m p := unshuffle (permutedMerges S (G k) m ((code k).symm p.1)) p.2
  correct k m le c key y y' x next := by
    simpa only [Equiv.symm_apply_apply] using permutedKey_correct S (G k) le c (forest (G k) key) y y' x next
  perm_efficient := efficient_iff.2 <| ptime_shuffle
    (fastPaths_merges S fast (by ptime) (by ptime) (ptime_forest fast (by ptime) (by ptime))) (by ptime) (by ptime)
  inverse_efficient := efficient_iff.2 <| ptime_unshuffle
    (fastPaths_merges S fast (by ptime) (by ptime) (ptime_forest fast (by ptime) (by ptime)))
    (.const 0) (fun _ => merges_le S _ _ _ _) (by ptime) (by ptime)
  permute_efficient c := efficient_iff.2 <| write.call (by ptime) <| ptime_permutedKey S fast (by ptime) (by ptime)
    (.const c) (btime_number (by ptime) (by ptime)) (ptime_forest fast (by ptime) (by ptime))
  eval_efficient := efficient_iff.2 <| ptime_shuffle
    (fastPaths_permutedMerges S fast (by ptime) (by ptime) (read.call (by ptime) (by ptime))) (by ptime) (by ptime)
  evalInverse_efficient := efficient_iff.2 <| ptime_unshuffle
    (fastPaths_permutedMerges S fast (by ptime) (by ptime) (read.call (by ptime) (by ptime)))
    (by polytime) (fun _ => permutedMerges_le S _ _ _) (by ptime) (by ptime)

/-- An algorithm has circuits of one polynomial size, whichever bit, length and place are wired into it. -/
theorem exists_size {X Y : ℕ → Type} [∀ k, Bits (X k)] [∀ k, Coded (X k)] [∀ k, Coded (Idx (X k))] [∀ k, Bits (Y k)]
    [∀ k, Coded (Y k)] [∀ k, Coded (Idx (Y k))] (f : ∀ k, Bool → (m y : ℕ) → X k → Y k)
    (hX : PSpace enc X) (hY : PSpace enc Y)
    (hf : PTime (ext (ext enc fun k : ℕ => Bool × Fin (k + 1) × Str k) fun a => X a.1) fun p =>
      f p.1.1 p.1.2.1 p.1.2.2.1 (num p.1.2.2.2) p.2) :
    ∃ T, PolyBounded T ∧ ∀ k c, ∀ m ≤ k, ∀ y < 2 ^ k, HasCirc (f k c m y) (T k) := by
  obtain ⟨size, bounded, circ⟩ := PTime.hasCirc
    (f := fun a : Σ k, Bool × Fin (k + 1) × Str k => f a.1 a.2.1 a.2.2.1 (num a.2.2.2)) hf (hX.pull _ ptree_ext)
    (hY.pull _ ptree_ext)
  obtain ⟨T, hT, le⟩ := bounded.exists_forall_le (by ptime)
  refine ⟨T, polyBounded_of_pbound hT, fun k c m hm y hy => ?_⟩
  simpa only [num_bin hy] using (circ ⟨k, c, ⟨m, by omega⟩, bin k y⟩).mono (le _)

include fast in
theorem exists_affords : ∃ g T : ℕ → ℕ, PolyBounded T ∧ ∀ k, Affords S (G k) (g k) (T k) := by
  obtain ⟨g, hg, circ⟩ := fast.polySize
  obtain ⟨a, ha, heights⟩ := exists_size (fun k => coinHeights S (k := k)) (by ptime [S.ptime_coins]) (by ptime)
    (ptime_coinHeights S (by ptime) (by ptime) (by ptime) (by polytime) (by ptime))
  obtain ⟨b, hb, key⟩ := exists_size (fun k c m => permutedKey S (G k) m c) (by ptime) (by ptime)
    (ptime_permutedKey S fast (by ptime) (by ptime) (by ptime) (by polytime) (by ptime))
  have coins : PolyBounded S.coins := polyBounded_of_pbound (S.ptime_coins PTime.self).pbound
  refine ⟨g, fun k => k * (2 * k) * g k + k * g k + S.coins k * g k + a k + b k, by fun_prop, fun k => ?_⟩
  dsimp only
  exact ⟨circ k, by omega, by omega, by omega, fun c h le y lt => (heights k c h le y lt).mono (by omega),
    fun c m le y lt => (key k c m le y lt).mono (by omega)⟩

theorem pspace_permutedKey : PSpace enc PermutedKey := by ptime

end Permutable

open Permutable in
/-- **The reduction, for any test.** A test that tells the two permuted keys apart breaks the generator, when it is put
behind a classical circuit of polynomial size. -/
theorem exists_permutableFamily {G : ∀ k, Str k → Str k × Str k} (fast : Efficient G) :
    ∃ (P : PermutableFamily) (size loss : ℕ → ℕ), PolyBounded size ∧ PolyBounded loss ∧ (∀ k m, P.length k m ≤ size k) ∧
      ∀ k, ∀ m ≤ k, ∀ y y' : Str m, number y' = number y + 1 →
        ∀ (D : Str (P.length k m) → Law F2) (ε : ℝ), 1 / 2 ^ k ≤ ε → Fools D (size k) ε (law (G k)) (unif _) →
          advantage D (law fun K => P.permute k m false (K, y, y')) (law fun K => P.permute k m true (K, y, y')) ≤
            loss k * ε := by
  obtain ⟨S⟩ := exists_midpointSampler
  obtain ⟨l, code, -, hl, write, read, wires⟩ := exists_flattening PermutedKey pspace_permutedKey
  obtain ⟨g, T, hT, affords⟩ := exists_affords S fast
  have hl := polyBounded_of_pbound hl.pbound
  have coins : PolyBounded S.coins := polyBounded_of_pbound (S.ptime_coins PTime.self).pbound
  refine ⟨family S fast code write read, fun k => l k + T k + T k + T k, fun k => 4 * k ^ 2 * (2 * k + S.coins k + 2),
    by fun_prop, by fun_prop, fun k _ => show l k ≤ l k + T k + T k + T k by omega, ?_⟩
  intro k m le y y' next (D : Str (l k) → Law F2) ε large fooled
  have hidden := fools_permutedKey (s := l k) (T := T k) fooled (affords k) (le_trans (by positivity) large) le
    (next.symm.trans_lt (number_lt y')) (code k) (wires k).1.hasCirc
  refine le_trans hidden ?_
  have := mul_le_mul_of_nonneg_left large (by positivity : (0 : ℝ) ≤ 4 * k ^ 2)
  rw [roundError, div_eq_mul_one_div]
  push_cast
  linarith only [this]

/-- Subexponential security survives a polynomial loss, and the sampler's error of `2 ^ (-k)`. -/
theorem subexponentially_of_loss {P Q : ℕ → ℕ → ℝ → Prop} {size loss : ℕ → ℕ} (h : Subexponentially P)
    (hP : Monotonic P) (hQ : Monotonic Q) (hsize : PolyBounded size) (hloss : PolyBounded loss)
    (reduction : ∀ k S ε, 1 / 2 ^ k ≤ ε → P k (S + size k) ε → Q k S (loss k * ε)) : Subexponentially Q :=
  Subexponentially.of_reduces (Level.and h (Level.of_le_inv_two_pow (.of_forall fun _ => le_rfl)) hP (monotonic_le _))
    (.linear (hP.and (monotonic_le _)) hQ (.const 1) hsize hloss
      (.of_forall fun k S ε _ ⟨secure, large⟩ => reduction k S ε large (by rwa [one_mul] at secure)))

/-- **A generator gives a secure permutable family.** -/
theorem permutableFamily_of_generator (h : GeneratorExists Subexponentially) : ∃ P : PermutableFamily, P.Secure := by
  obtain ⟨G, fast, secure⟩ := h
  obtain ⟨P, size, loss, hsize, hloss, -, reduction⟩ := exists_permutableFamily fast
  exact ⟨P, subexponentially_of_loss secure (by monotonic)
    (fun _ _ _ _ _ h hS hε m le y y' next => (h m le y y' next).mono hS hε) hsize hloss
    fun k S ε large random m le y y' next D hD =>
      reduction k m le y y' next (fun key => .pure (D key)) ε large fun _ hg => random _ (hD.comp hg)⟩

end LossyFunctions
