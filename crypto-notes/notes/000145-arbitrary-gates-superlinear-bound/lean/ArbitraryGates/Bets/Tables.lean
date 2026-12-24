import ArbitraryGates.Background.Cost
import ArbitraryGates.Background.Scan
import Shared.Complexity.Circuit.Sorting

/-! # Many look-ups share one table (Lemma 7.2)

One look-up in a table of `2 ^ r` bits takes about `2 ^ r` gates. But `2 ^ r` look-ups take only O(r³) gates each:
Batcher's network sorts the requests together with the entries, a scan copies each entry to the requests behind it, and
a second sort takes them home. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096

/-- The number of gates for each look-up, if addresses have `r` bits. -/
@[irreducible] def lookupGates (r : ℕ) : ℕ := 1000 * (r + 1) ^ 3

/-- Batcher's network, on items that begin with their keys. -/
abbrev sortByKey {n k : ℕ} {ω : Type} : (Fin n → Word k × ω) → Fin n → Word k × ω :=
  Batcher.sort fun item => num item.1

theorem sortByKey_sorts {n k : ℕ} {ω : Type} (x : Fin n → Word k × ω) :
    ∃ σ : Equiv.Perm (Fin n), sortByKey x = x ∘ σ ∧ Monotone fun p => num (x (σ p)).1 := by
  obtain ⟨σ, same⟩ := Batcher.sort_perm (fun item => num item.1) x
  have sorted := Batcher.sort_monotone (fun item => num item.1) x
  rw [same] at sorted
  exact ⟨σ, same, sorted⟩

theorem hasCirc_sortByKey (r k : ℕ) (ω : Type) [Bits ω] :
    HasCirc (sortByKey : (Fin (2 ^ r) → Word k × ω) → _) (2 ^ r * (r * r * (9 * k + 3 * len ω))) := by
  refine (Batcher.hasCirc_sort (c := 6 * k) (by gates) _).mono ?_
  rw [Nat.clog_pow _ _ one_lt_two]
  lengths
  linarith

/-- Senders offer bits under distinct keys, and receivers fetch them. -/
theorem exists_fetch (r : ℕ) : ∃ fetch : (Fin (2 ^ r) → Word r × Bool) × (Word r → Word r) → Word r → Bool,
    HasCirc fetch (2 ^ r * lookupGates r) ∧ ∀ senders keys i j, (Injective fun j => (senders j).1) →
      (senders j).1 = keys i → fetch (senders, keys) i = (senders j).2 := by
  obtain ⟨place⟩ : Nonempty (Fin (2 ^ r) ⊕ Word r ↪ Fin (2 ^ (r + 1))) :=
    Embedding.nonempty_of_card_le (by lengths; omega)
  have flag : HasCirc (fun x : (Fin (2 ^ r) → Word r × Bool) × (Word r → Word r) =>
    (fun j => (true, x.1 j), x.2)) 0 := by gates
  have sort := (hasCirc_sortByKey (r + 1) _ _).comp ((hasCirc_lineUp place).comp flag)
  have back := (hasCirc_sortByKey (r + 1) _ _).comp (hasCirc_copyForward.comp sort)
  have read : HasCirc (fun (y : Fin (2 ^ (r + 1)) → Word (r + 1) × Bool × Bool) i => (y (place (.inr i))).2.2) 0 := by
    gates
  refine ⟨_, (read.comp back).mono ?_, fun senders keys i j distinct same => ?_⟩
  · rw [lookupGates, pow_three]
    cost [r.le_add_right 1, Nat.pow_succ 2 r]
  obtain ⟨σ, first, sorted⟩ := sortByKey_sorts (lineUp place (fun j => (true, senders j), keys))
  obtain ⟨τ, second, home⟩ := sortByKey_sorts (copyForward (lineUp place (fun j => (true, senders j), keys) ∘ σ))
  have received := sort_scan_sort place _ sorted home i
  simp only [first, second, comp_apply] at received ⊢
  split_ifs at received
  · obtain ⟨j', sent⟩ := received
    replace sent : senders j' = _ := congrArg Prod.snd sent
    rw [distinct (same.trans (congrArg Prod.fst sent).symm), sent]
  · exact absurd (by rw [← same]) (received j (senders j).2)

/-- **Lemma 7.2.** -/
theorem hasCirc_one_table (r : ℕ) :
    HasCirc (fun (x : (Word r → Bool) × (Word r → Word r)) i => x.1 (x.2 i)) (2 ^ r * lookupGates r) := by
  obtain ⟨fetch, cheap, right⟩ := exists_fetch r
  have wiring : HasCirc (fun x : (Word r → Bool) × (Word r → Word r) =>
    (fun j => (binEquiv r j, x.1 (binEquiv r j)), x.2)) 0 := by gates
  refine (cheap.comp wiring).congr fun x => funext fun i => ?_
  rw [right _ _ i ((binEquiv r).symm (x.2 i)) (binEquiv r).injective (by simp), Equiv.apply_symm_apply]

/-- So `2 ^ r` copies of any function of at most `r` bits are cheap. -/
theorem hasCirc_fixed_table {α : Type} [Strings α] {r : ℕ} (f : α → Bool) (short : len α ≤ r) :
    HasCirc (fun (x : Word r → α) u => f (x u)) (2 ^ r * lookupGates r) := by
  have wiring : HasCirc (fun x : Word r → α =>
    (fun address : Word r => f (recode α address), fun u => recode (Word r) (x u))) 0 := by gates
  exact ((hasCirc_one_table r).comp wiring).congr fun x => funext fun u =>
    congrArg f (recode_recode (by rwa [len_word]) (x u)).symm

/-- Any number of readers are divided into sets of `2 ^ r`. -/
theorem hasCirc_any_readers (r : ℕ) (I : Type) [Fintype I] :
    HasCirc (fun (x : (Word r → Bool) × (I → Word r)) i => x.1 (x.2 i))
      ((Fintype.card I + 2 ^ r) * lookupGates r) := by
  obtain ⟨seat⟩ : Nonempty (I ↪ Word r × Fin (Fintype.card I / 2 ^ r + 1)) :=
    Embedding.nonempty_of_card_le (by lengths; exact (Nat.lt_mul_div_succ _ (Nat.two_pow_pos r)).le)
  have sets := HasCirc.pi_const (f := fun (x : (Word r → Bool) × (I → Word r)) s p => x.1 (extend seat x.2 0 (p, s)))
    fun s => (hasCirc_one_table r).comp_proj (IsProj.id.fst.prodMk
      (IsProj.pi fun p => (IsProj.apply (p, s)).comp (IsProj.extend seat IsProj.id.snd (IsProj.const 0))))
  have read : HasCirc (fun (y : _ → Word r → Bool) i => y (seat i).2 (seat i).1) 0 := by gates
  refine ((read.comp sets).congr fun x => by simp only [seat.injective.extend_apply]).mono ?_
  rw [Fintype.card_fin, Nat.zero_add, ← Nat.mul_assoc, Nat.succ_mul]
  gcongr
  exact Nat.div_mul_le_self _ _

/-- There may be many tables, as long as the wiring determines which of them each reader consults. -/
theorem hasCirc_many_tables (r : ℕ) {I V : Type} [Fintype I] [Fintype V] (table : I → V) :
    HasCirc (fun (x : (Word r → V → Bool) × (I → Word r)) i => x.1 (x.2 i) (table i))
      ((Fintype.card I + Fintype.card V * 2 ^ r) * lookupGates r) := by
  classical
  have wiring (v : V) : HasCirc (fun x : (Word r → V → Bool) × (I → Word r) =>
    (fun a => x.1 a v, fun i : {i // table i = v} => x.2 i)) 0 := by gates
  have all := HasCirc.pi (f := fun (x : (Word r → V → Bool) × (I → Word r)) v (i : {i // table i = v}) => x.1 (x.2 i) v)
    fun v => (hasCirc_any_readers r {i // table i = v}).comp (wiring v)
  refine Circ.rewire (all.mono ?_) fun j => ⟨⟨table j.1, ⟨j.1, rfl⟩, j.2⟩, fun _ => rfl⟩
  simp only [Nat.add_zero]
  rw [← sum_mul, sum_add_distrib, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv table)]
  simp

end ArbitraryGates
