import EitherKEM.Circuits.Residues
import Shared.Complexity.Circuit.Sorting
/-!
# Circuits for a column of the LWE matrix, and for a secret vector

The spare numbers of a column wait in a queue, which moves up whenever one is used. A secret vector comes out of a
sorting network.
-/
noncomputable section
namespace EitherKEM.Circuits
open Complexity hiding Bits
open ShannonKEM (Bits)
open OneInstance (Zq)
variable {α ι : Type} [Wired α] {S k : ℕ}

/-! ## A column -/

/-- The first `S + 1` numbers of a list, with zeros after its end. -/
def window (S : ℕ) (l : List ℕ) (r : Fin (S + 1)) : Zq := (l.getD r 0 : ℕ)

theorem window_cons (a : ℕ) (l : List ℕ) : window S (a :: l) = Fin.cons (a : Zq) (Fin.init (window S l)) := by
  funext r
  induction r using Fin.cases <;> simp [window, Fin.init]

theorem window_tail {l : List ℕ} (short : l.length ≤ S + 1) : window S l.tail = Fin.snoc (Fin.tail (window S l)) 0 := by
  funext r
  induction r using Fin.lastCases <;> simp [window, Fin.tail, List.getElem?_eq_none short]

theorem hasCirc_spare {w : ι → α → ℕ} (h : ∀ p, HasNumber 13 (w p) 0) (l : List ι) :
    HasCirc (fun x => window S ((l.map (w · x)).filter (· ≠ 8191))) (l.length * (39 * S + 200)) := by
  induction l with
  | nil => exact (IsProj.const (window S [])).hasCirc
  | cons p l ih =>
    have given := IsProj.id (α := α × (Fin (S + 1) → Zq))
    have new := (h p).comp_proj given.fst
    have old := given.snd.hasCirc (s := 0)
    have push : IsProj fun y : Zq × (Fin (S + 1) → Zq) => (Fin.cons y.1 (Fin.init y.2) : Fin (S + 1) → Zq) :=
      IsProj.id.fst.cons (isProj_comp IsProj.id.snd Fin.castSucc)
    have step := ((new.eq_const 8191).ite old (push.comp_circ (new.residue.prodMk old))).mono (t := 39 * S + 200)
      (by simp only [len_fun, Fintype.card_fin, len_residue]; omega)
    refine ((ih.share step).mono (Nat.succ_mul ..).ge).congr fun x => ?_
    by_cases rejected : w p x = 8191 <;> simp [rejected, window_cons]

theorem count_take_succ (l : List ℕ) (i : ℕ) :
    (l.take (i + 1)).count 8191 = (l.take i).count 8191 + if l.getD i 0 = 8191 then 1 else 0 := by
  rw [List.take_add_one, List.count_append, List.getD_eq_getElem?_getD]
  cases l[i]? <;> simp [List.count_cons]

theorem hasCirc_column {N : ℕ} (n S : ℕ) (room : N ≤ n + (S + 1)) {w : Fin N → α → ℕ}
    (h : ∀ p, HasNumber 13 (w p) 0) :
    HasCirc (fun x i => (column n (.ofFn (w · x)) i : Zq))
      ((S + 1) * (39 * S + 200) + n * (39 * S + 52) + n * 200) := by
  let numbers x := List.ofFn (w · x)
  let queue (i : ℕ) x := (((numbers x).drop n).filter (· ≠ 8191)).drop (((numbers x).take i).count 8191)
  have short (i x) : (queue i x).length ≤ S + 1 :=
    ((List.drop_sublist ..).trans List.filter_sublist).length_le.trans (by simp [numbers]; omega)
  have given := IsProj.id (α := α × (Fin (S + 1) → Zq))
  have number (i : ℕ) : HasNumber 13 (fun y : α × (Fin (S + 1) → Zq) => (numbers y.1).getD i 0) 0 := by
    by_cases inside : i < N
    · exact ((h ⟨i, inside⟩).comp_proj given.fst).weaken le_rfl le_rfl fun _ => by simp [numbers, inside]
    · exact (HasNumber.const (Nat.two_pow_pos 13)).weaken le_rfl le_rfl fun _ => by simp [numbers, inside]
  have first : HasCirc (fun x => window S (queue 0 x)) ((S + 1) * (39 * S + 200)) :=
    ((hasCirc_spare h ((List.finRange N).drop n)).mono (Nat.mul_le_mul_right _ (by simp; omega))).congr fun x => by
      simp [queue, numbers, List.ofFn_eq_map]
  have step (i : ℕ) := (((number i).eq_const 8191).ite ((given.snd.tail.snoc (IsProj.const 0)).hasCirc (s := 0))
    (given.snd.hasCirc (s := 0))).mono (t := 39 * S + 52) (by simp only [len_fun, Fintype.card_fin, len_residue]; omega)
  have queues := hasCirc_scan (state := fun i x => window S (queue i x)) first step (n := n) fun i x => by
    dsimp only
    split_ifs with rejected
    · rw [← window_tail (short i x)]
      simp only [queue, count_take_succ, ite_eq_left rejected, List.tail_drop]
    · simp only [queue, count_take_succ, ite_eq_right rejected, Nat.add_zero]
  have entry (i : Fin n) :=
    ((((number i).eq_const 8191).ite ((isProj_at given.snd 0).hasCirc (s := 0)) (number i).residue).mono (t := 200)
      (by simp)).comp_proj (f := fun y : α × (Fin (n + 1) → Fin (S + 1) → Zq) => (y.1, y.2 i.castSucc)) (by fun_prop)
  refine ((queues.share (HasCirc.pi_const entry)).mono (by simp)).congr fun x => funext fun i => ?_
  dsimp only [column, numbers]
  split_ifs
  · simp [window, queue, numbers]
  · rfl

/-! ## A secret vector -/

theorem mergeSort_eq_network {b : ℕ} (v : Fin k → Fin b → F2) :
    (List.ofFn fun p => num (v p)).mergeSort = List.ofFn fun p => num (Batcher.sort num v p) := by
  obtain ⟨σ, permuted⟩ := Batcher.sort_perm num v
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_mergeSort' (· ≤ ·) _)
    (List.pairwise_ofFn.2 fun _ _ lt => Batcher.sort_monotone num v lt.le) ((List.mergeSort_perm _ _).trans ?_)
  rw [permuted]
  exact (σ.ofFn_comp_perm fun p => num (v p)).symm

theorem shuffled_eq_network {b : ℕ} {list : List ℕ} {r : Fin k → ℕ} (small : ∀ p, r p / 4 * 4 + list.getD p 0 < 2 ^ b)
    (p : Fin k) : shuffled list r p = (-1) ^ (r p % 2 ^ 1) *
      (num (Batcher.sort num (fun p => bin b (r p / 4 * 4 + list.getD p 0)) p) % 2 ^ 2 : ℕ) := by
  have network := mergeSort_eq_network fun p => bin b (r p / 4 * 4 + list.getD p 0)
  have read (v : Fin k → ℕ) : (List.ofFn v).getD p 0 = v p := by simp
  simp only [fun p => num_bin (small p)] at network
  simp only [shuffled, network, read, neg_one_pow_eq_pow_mod_two (R := ℤ) (r p), Nat.reducePow]

theorem hasCirc_shuffled {b : ℕ} (wide : 2 ≤ b ∧ b ≤ 32) (list : List ℕ) (small : ∀ p, list.getD p 0 < 2 ^ 2)
    (few : k ≤ 2 ^ 14) :
    HasCirc (fun (r : Fin k → Bits (Fin b)) p => (shuffled list (num ∘ r) p : Zq)) (2 ^ 16 * k) := by
  have given := IsProj.id (α := (Fin k → Bits (Fin b)) × (Fin k → Fin b → F2))
  have word (p : Fin k) : HasNumber b (fun r : Fin k → Bits (Fin b) => num (r p) / 4 * 4 + list.getD p 0) 0 :=
    ((HasNumber.const (small p)).concat
      ((HasNumber.wires (isProj_at IsProj.id p)).div_pow 2 (b - 2) (show b ≤ _ by omega))).weaken
      (by omega) le_rfl fun r => by omega
  have sorted := (Batcher.hasCirc_sort (key := num) ((hasCirc_num_lt b).congr fun _ => by congr) k).comp <|
    .pi_const (f := fun (r : Fin k → Bits (Fin b)) p => bin b (num (r p) / 4 * 4 + list.getD p 0))
      fun p => (word p).circuit
  have entry (p : Fin k) := (((HasNumber.wires (isProj_at given.fst p)).mod_pow 1).cases fun sign =>
    ((HasNumber.wires (isProj_at given.snd p)).mod_pow 2).table fun size => (((-1) ^ sign * size : ℤ) : Zq)).mono
      (t := 278) (by simp)
  refine ((sorted.share (HasCirc.pi_const entry)).mono ?_).congr fun r => funext fun p =>
    congrArg Int.cast (shuffled_eq_network (fun p => (word p).lt r) p)
  have network := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.clog_le_of_le_pow few) 2)
    (Nat.mul_le_mul_left k (show 4 * b + 3 * len (Fin b → F2) ≤ 224 by simp; omega))
  rw [Fintype.card_fin]
  omega

end EitherKEM.Circuits
