import Mathlib

/-!
# Ordered products

Products in a group that need not be commutative, their initial parts, and their division into blocks.
-/

noncomputable section
namespace SpnFromLpn.Decoder

variable {Γ : Type} [Group Γ] {m n : ℕ} {θ θ' : Fin n → Γ} {p : Prop} {γ γ' : Γ}

open Classical in
/-- A factor that is present only if `p` holds. -/
def onlyIf (p : Prop) (γ : Γ) : Γ := if p then γ else 1

theorem onlyIf_pos (h : p) : onlyIf p γ = γ := ite_eq_left h
theorem onlyIf_neg (h : ¬p) : onlyIf p γ = 1 := ite_eq_right h
@[simp] theorem onlyIf_true : onlyIf True γ = γ := onlyIf_pos trivial
@[simp] theorem onlyIf_false : onlyIf False γ = 1 := onlyIf_neg id
@[simp] theorem onlyIf_one : onlyIf p (1 : Γ) = 1 := by by_cases h : p <;> simp [h]

theorem onlyIf_congr (h : p → γ = γ') : onlyIf p γ = onlyIf p γ' := by
  by_cases hp : p
  · rw [h hp]
  · rw [onlyIf_neg hp, onlyIf_neg hp]

theorem onlyIf_eq_iff (ne : γ' ≠ 1) : onlyIf p γ = γ' ↔ p ∧ γ = γ' := by by_cases h : p <;> simp [h, ne.symm]

/-- The product of all the factors. -/
def total (θ : Fin n → Γ) : Γ := (List.ofFn θ).prod

/-- The product of the factors before the `j`th. -/
def before (θ : Fin n → Γ) (j : Fin n) : Γ := Fin.partialProd θ j.castSucc

theorem total_succ (θ : Fin (n + 1) → Γ) : total θ = θ 0 * total fun i => θ i.succ := by simp [total]

theorem total_congr (h : ∀ i, θ i = θ' i) : total θ = total θ' := congrArg total (funext h)

theorem total_eq_one (h : ∀ i, θ i = 1) : total θ = 1 := List.prod_eq_one (List.forall_mem_ofFn_iff.2 h)

@[simp] theorem total_one : (total fun _ : Fin n => (1 : Γ)) = 1 := total_eq_one fun _ => rfl

theorem total_split (θ : Fin n → Γ) (k : Fin n) :
    total θ = (total fun i => onlyIf (i < k) (θ i)) * θ k * total fun i => onlyIf (k < i) (θ i) := by
  induction k using Fin.succRec with
  | zero => simp [total_succ]
  | succ _ k ih => simp [total_succ, ih fun i => θ i.succ, mul_assoc]

theorem total_eq_single (k : Fin n) (h : ∀ i ≠ k, θ i = 1) : total θ = θ k := by
  simp [total, List.ofFn_eq_map, List.prod_map_eq_pow_single k θ fun i ne _ => h i ne]

/-- Factors that are 1 may be left out. -/
theorem total_eq_prod_of_sorted {l : List (Fin n)} (sorted : l.Pairwise (· < ·)) (h : ∀ i ∉ l, θ i = 1) :
    total θ = (l.map θ).prod := by
  have same : (List.finRange n).filter (· ∈ l) = l := ((List.pairwise_lt_finRange n).filter _).eq_of_mem_iff sorted (by simp)
  rw [total, List.ofFn_eq_map, ← same]
  induction List.finRange n with
  | nil => rfl
  | cons i _ ih => by_cases hi : i ∈ l <;> simp [hi, h i, ih]

/-- The factors that matter may be renumbered in the same order. -/
theorem total_reindex {s : Finset (Fin m)} (rank : Fin m → Fin n) {Θ : Fin m → Γ}
    (mono : ∀ I ∈ s, ∀ J, I < J → rank I < rank J) (hit : ∀ I ∈ s, θ (rank I) = Θ I)
    (miss : ∀ r, (∀ I ∈ s, rank I ≠ r) → θ r = 1) : total θ = total fun I => onlyIf (I ∈ s) (Θ I) := by
  obtain ⟨l, sorted, mem⟩ : ∃ l : List (Fin m), l.Pairwise (· < ·) ∧ ∀ I, I ∈ l ↔ I ∈ s :=
    ⟨_, s.sortedLT_sort.pairwise, by simp⟩
  have ranks : (l.map rank).Pairwise (· < ·) :=
    List.pairwise_map.2 (sorted.imp_of_mem fun hI _ => mono _ ((mem _).1 hI) _)
  rw [total_eq_prod_of_sorted ranks fun r hr => miss r fun I hI e => hr (List.mem_map.2 ⟨I, (mem I).2 hI, e⟩),
    total_eq_prod_of_sorted (θ := fun I => onlyIf (I ∈ s) (Θ I)) sorted fun I hI => onlyIf_neg (mt (mem I).2 hI),
    List.map_map]
  exact congrArg _ (List.map_congr_left fun I hI => (hit I ((mem I).1 hI)).trans (onlyIf_pos ((mem I).1 hI)).symm)

/-! ## Initial parts -/

theorem partialProd_last (θ : Fin n → Γ) : Fin.partialProd θ (.last n) = total θ := by
  rw [Fin.partialProd, List.take_of_length_le (by simp), total]

theorem before_eq_total (θ : Fin n → Γ) (j : Fin n) : before θ j = total fun i => onlyIf (i < j) (θ i) := by
  unfold before
  induction j using Fin.succRec with
  | zero => simp
  | succ _ j ih => rw [← Fin.succ_castSucc, Fin.partialProd_succ', ih]; simp [total_succ, Fin.tail]

theorem before_congr {j : Fin n} (h : ∀ i < j, θ i = θ' i) : before θ j = before θ' j := by
  rw [before_eq_total, before_eq_total]
  exact total_congr fun i => onlyIf_congr (h i)

/-- Each `u j` is displaced by the factors before it. If a factor depends only on the `u i` up to its own position, then the
displacements can be undone one at a time. -/
theorem eq_of_before_mul_eq {u u' : Fin n → Γ} (h : ∀ j, before θ j * u j = before θ' j * u' j)
    (online : ∀ j, (∀ i ≤ j, u i = u' i) → θ j = θ' j) : u = u' := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have same : before θ j = before θ' j := before_congr fun i hi => online i fun r hr => ih r (hr.trans_lt hi)
    exact mul_left_cancel (same ▸ h j)

/-! ## Blocks -/

/-- The `j`th position of the `i`th block. -/
def place (i : Fin m) (j : Fin n) : Fin (m * n) := i.mkDivMod j

/-- The block that a position lies in. -/
def block (p : Fin (m * n)) : Fin m := p.divNat

/-- The number of a position within its block. -/
def offset (p : Fin (m * n)) : Fin n := p.modNat

@[simp] theorem block_place (i : Fin m) (j : Fin n) : block (place i j) = i := Fin.divNat_mkDivMod i j

@[simp] theorem offset_place (i : Fin m) (j : Fin n) : offset (place i j) = j := Fin.modNat_mkDivMod i j

theorem exists_place (p : Fin (m * n)) : ∃ i j, place i j = p := ⟨_, _, p.divNat_mkDivMod_modNat⟩

theorem place_lt_place {i i' : Fin m} (h : i < i') (j j' : Fin n) : place i j < place i' j' :=
  show n * i + j < n * i' + j' by nlinarith [j.isLt, Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)]

theorem place_lt_place_iff {i : Fin m} {j j' : Fin n} : place i j < place i j' ↔ j < j' := Nat.add_lt_add_iff_left

theorem total_blocks (θ : Fin (m * n) → Γ) : total θ = total fun i => total fun j => θ (place i j) := by
  simp only [total, List.ofFn_mul, List.prod_flatten, List.map_ofFn, Function.comp_def, place, Fin.mkDivMod, mul_comm n]

theorem before_place (θ : Fin (m * n) → Γ) (i : Fin m) (j : Fin n) :
    before θ (place i j) = before (fun i => total fun j => θ (place i j)) i * before (fun j => θ (place i j)) j := by
  have later {i'} (h : i < i') (j') : ¬place i' j' < place i j := (place_lt_place h j j').not_gt
  rw [before_eq_total, total_blocks, total_split _ i, before_eq_total, before_eq_total]
  refine (congrArg₂ _ (congrArg₂ _ (total_congr fun i' => onlyIf_congr fun h => ?_) ?_)
    (total_eq_one fun i' => (onlyIf_congr fun h => ?_).trans onlyIf_one)).trans (mul_one _)
  · simp [place_lt_place h]
  · simp only [place_lt_place_iff]
  · simp only [later h, onlyIf_false, total_one]

end SpnFromLpn.Decoder
