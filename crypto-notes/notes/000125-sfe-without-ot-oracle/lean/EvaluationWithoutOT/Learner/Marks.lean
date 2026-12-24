import EvaluationWithoutOT.Learner.Eve
import EvaluationWithoutOT.Background.Few

/-! # Eve's marks only grow, and few marks concern few things -/

namespace EvaluationWithoutOT

variable {M M' : List Mark} {x : Item} {pk pk' : PublicKey} {H : Header} {s t t' : ℕ}

instance : Inhabited Item := ⟨.key ⟨0, false, 0⟩⟩

/-! ## Items -/

theorem Item.Small.mono (h : x.Small s t) (le : t ≤ t') : x.Small s t' := by
  cases x
  exacts [h, ⟨h.1, h.2.trans le⟩, h, ⟨h.1, h.2.trans le⟩]

theorem few_names (x : Item) : Few {pk | x.Names pk} 2 := by
  cases x with
  | held p => exact (Few.single p).mono (fun _ => Eq.symm) (by omega)
  | opened H w => exact (Few.bool.image H.key).mono (fun pk e => ⟨pk.role, trivial, e⟩) le_rfl
  | _ => exact Few.empty fun _ => id

theorem small_of_names (small : x.Small s t) (h : x.Names pk) : pk.κ ≤ s := by
  cases x with
  | held p => exact (congrArg PublicKey.κ h).symm.trans_le small
  | opened H w => exact (congrArg PublicKey.κ h).symm.trans_le small.1
  | _ => exact h.elim

/-- An item names at most one public key of each role. -/
theorem eq_of_names (h : x.Names pk) (h' : x.Names pk') (role : pk.role = pk'.role) : pk = pk' := by
  cases x with
  | held p => exact Eq.trans (Eq.symm h) h'
  | opened H w => exact Eq.trans (Eq.symm h) (role ▸ h')
  | _ => exact h.elim

/-! ## Later marks -/

theorem marked_mono (h : M' <:+ M) : Marked M' x → Marked M x := fun ⟨m, hm, e⟩ => ⟨m, h.subset hm, e⟩

theorem touched_mono (h : M' <:+ M) : Touched M' H → Touched M H :=
  fun ⟨w, hw⟩ => ⟨w, hw.imp (marked_mono h) (marked_mono h)⟩

theorem knownKeys_mono {known : Finset Key} (h : M' <:+ M) : knownKeys known M' ⊆ knownKeys known M :=
  fun _ hk => Or.imp_right (marked_mono h) hk

theorem openedWords_mono (h : M' <:+ M) (H : Header) : openedWords M' H ⊆ openedWords M H :=
  fun _ ⟨w, hw, e⟩ => ⟨w, marked_mono h hw, e⟩

theorem owner_mono (h : M' <:+ M) {p : Party} (e : owner M' pk = some p) : owner M pk = some p := by
  obtain ⟨l, rfl⟩ := h
  induction l with
  | nil => exact e
  | cons m l ih => simp [owner, ih]

theorem owner_none (h : M' <:+ M) (e : owner M pk = none) : owner M' pk = none := by
  cases e' : owner M' pk with
  | none => rfl
  | some p => simp [owner_mono h e'] at e

theorem owner_eq_none : owner M pk = none ↔ ∀ m ∈ M, ¬m.item.Names pk := by
  induction M with
  | nil => simp [owner]
  | cons m M ih => simp [owner, ih, and_comm]

theorem status_mono {known : Finset Key} (h : M' <:+ M) (H : Header) (sk : Role → ℕ) :
    (status known M' H sk).Before (status known M H sk) :=
  ⟨fun _ hj => knownKeys_mono h hj, fun _ => marked_mono h, openedWords_mono h H,
    fun ⟨p, first, second⟩ => ⟨p, owner_mono h first, owner_mono h second⟩⟩

/-! ## Few marks -/

theorem Marked.small (h : Marked M x) (small : ∀ m ∈ M, m.item.Small s t) : x.Small s t :=
  have ⟨m, hm, e⟩ := h
  e ▸ small m hm

theorem Touched.small (h : Touched M H) (small : ∀ m ∈ M, m.item.Small s t) : H.κ ≤ s := by
  obtain ⟨w, marked | marked⟩ := h <;> exact (marked.small small).1

theorem small_of_owned (small : ∀ m ∈ M, m.item.Small s t) (owned : owner M pk ≠ none) : pk.κ ≤ s :=
  by_contra fun large => owned (owner_eq_none.2 fun m hm names => large (small_of_names (small m hm) names))

theorem few_markedKeys (M : List Mark) : Few {k | Marked M (.key k)} M.length :=
  ((Few.list M).bind (f := fun m => {k | m.item = .key k}) fun _ _ =>
    Few.subsingleton fun _ a _ b => Item.key.inj (Eq.trans (Eq.symm a) b)).of_le (Nat.mul_one _).le

theorem few_owned (M : List Mark) : Few {pk | owner M pk ≠ none} (M.length * 2) :=
  ((Few.list M).bind fun m _ => few_names m.item).mono
    (fun _ owned => by_contra fun no => owned (owner_eq_none.2 fun m hm names => no ⟨m, hm, names⟩)) le_rfl

theorem few_touched (M : List Mark) : Few {H | Touched M H} M.length :=
  ((Few.list M).bind (f := fun m => {H | ∃ w, m.item = .noted H w ∨ m.item = .opened H w}) fun m _ =>
    Few.subsingleton (by rintro H ⟨w, e | e⟩ H' ⟨w', e'⟩ <;> simp [e] at e' <;> exact e'.1)).mono
    (by rintro H ⟨w, ⟨m, hm, e⟩ | ⟨m, hm, e⟩⟩ <;> exact ⟨m, hm, w, by simp [e]⟩) (Nat.mul_one _).le

theorem few_markedWords (small : ∀ m ∈ M, m.item.Small s t) (H : Header) :
    Few {w | Marked M (.noted H w) ∨ w ∈ openedWords M H} (M.length * (t + 1)) := by
  let word : Item → Word := fun | .noted _ w | .opened _ w => w | _ => []
  have short (x : Item) (h : x.Small s t) : (word x).length ≤ t := by
    cases x
    exacts [Nat.zero_le _, h.2, Nat.zero_le _, h.2]
  refine ((Few.list M).bind fun m hm => Few.prefixes (short _ (small m hm))).mono ?_ le_rfl
  rintro w (⟨m, hm, e⟩ | ⟨w', ⟨m, hm, e⟩, pre⟩) <;> refine ⟨m, hm, ?_⟩ <;> rw [e]
  exacts [List.prefix_refl w, pre]

theorem few_openedWords (small : ∀ m ∈ M, m.item.Small s t) (H : Header) :
    Few (openedWords M H) (M.length * (t + 1)) :=
  (few_markedWords small H).mono (fun _ => Or.inr) le_rfl

end EvaluationWithoutOT
