import Walking.Definitions.RandomOracle
/-! Defines enumerations of products, disjoint unions, subsets and function spaces of finite sets. Proves that finite
sums of rationals are linear, monotone and invariant under bijections, and that a sum is nonnegative if it is
nonnegative over each cell of a partition. -/
namespace QueryModel
open Classical

section lsum
variable {α β : Type}

@[simp] theorem lsum_nil (φ : α → Rat) : lsum [] φ = 0 := rfl
@[simp] theorem lsum_cons (a : α) (l : List α) (φ : α → Rat) :
    lsum (a :: l) φ = φ a + lsum l φ := rfl

theorem lsum_append (l l' : List α) (φ : α → Rat) :
    lsum (l ++ l') φ = lsum l φ + lsum l' φ := by
  induction l with
  | nil => simp [Rat.zero_add]
  | cons a l ih => simp [ih, Rat.add_assoc]

theorem lsum_map (l : List α) (g : α → β) (φ : β → Rat) :
    lsum (l.map g) φ = lsum l (fun a => φ (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem lsum_flatMap (l : List α) (g : α → List β) (φ : β → Rat) :
    lsum (l.flatMap g) φ = lsum l (fun a => lsum (g a) φ) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, lsum_append, ih]

theorem lsum_perm {l l' : List α} (h : l.Perm l') (φ : α → Rat) : lsum l φ = lsum l' φ := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp; grind
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem lsum_add (l : List α) (φ ψ : α → Rat) :
    lsum l (fun a => φ a + ψ a) = lsum l φ + lsum l ψ := by
  induction l with
  | nil => simp [Rat.zero_add]
  | cons a l ih => simp [ih]; grind

theorem lsum_mul (l : List α) (c : Rat) (φ : α → Rat) :
    lsum l (fun a => c * φ a) = c * lsum l φ := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; grind

theorem lsum_const (l : List α) (c : Rat) : lsum l (fun _ => c) = (l.length : Rat) * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; grind

theorem lsum_mono (l : List α) {φ ψ : α → Rat} (h : ∀ a, a ∈ l → φ a ≤ ψ a) :
    lsum l φ ≤ lsum l ψ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp; grind

theorem lsum_congr (l : List α) {φ ψ : α → Rat} (h : ∀ a, a ∈ l → φ a = ψ a) :
    lsum l φ = lsum l ψ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem lsum_swap (l : List α) (l' : List β) (φ : α → β → Rat) :
    lsum l (fun a => lsum l' (fun b => φ a b)) = lsum l' (fun b => lsum l (fun a => φ a b)) := by
  induction l with
  | nil => simp [lsum_const]
  | cons a l ih => simp [ih, lsum_add]

theorem lsum_indicator {l : List α} (hn : l.Nodup) {c : α} (hc : c ∈ l) :
    lsum l (fun a => if a = c then 1 else 0) = 1 := by
  induction l with
  | nil => simp at hc
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    by_cases h : a = c
    · subst h
      have : lsum l (fun b => if b = a then (1 : Rat) else 0) = lsum l (fun _ => 0) :=
        lsum_congr l (fun b hb => by
          have : b ≠ a := fun e => hn.1 (e ▸ hb)
          simp [this])
      simp [this, lsum_const, Rat.add_zero]
    · have hc' : c ∈ l := by
        rcases List.mem_cons.1 hc with e | e
        · exact absurd e.symm h
        · exact e
      simp [h, ih hn.2 hc', Rat.zero_add]

end lsum

/-! ## Instances -/

/-- Remove duplicates (classically). -/
noncomputable def dedup {α : Type} : List α → List α
  | [] => []
  | a :: l => if a ∈ l then dedup l else a :: dedup l

theorem mem_dedup {α : Type} (l : List α) (x : α) : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih => unfold dedup; split <;> grind

theorem nodup_dedup {α : Type} (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih =>
    unfold dedup; split
    · exact ih
    · rw [List.nodup_cons, mem_dedup]; exact ⟨by assumption, ih⟩

/-- Any list that contains every element gives an enumeration. -/
@[reducible] noncomputable def Enum.ofComplete {α : Type} (l : List α) (h : ∀ x, x ∈ l) : Enum α :=
  ⟨dedup l, nodup_dedup l, fun x => (mem_dedup l x).2 (h x)⟩

instance : Enum Unit := ⟨[()], by simp, by simp⟩
instance : Enum Bool := ⟨[false, true], by simp, by intro x; cases x <;> simp⟩
instance (n : Nat) : Enum (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

theorem nodup_map_inj {α β : Type} {g : α → β} (hg : ∀ a b, g a = g b → a = b) {l : List α}
    (h : l.Nodup) : (l.map g).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact h.imp (fun hne e => hne (hg _ _ e))

instance {α β : Type} [Enum α] [Enum β] : Enum (α × β) where
  elems := (Enum.elems (α := α)).flatMap (fun a => (Enum.elems (α := β)).map (fun b => (a, b)))
  nodup := by
    unfold List.Nodup
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => nodup_map_inj (fun _ _ e => (Prod.mk.inj e).2) Enum.nodup, ?_⟩
    refine (Enum.nodup (α := α)).imp ?_
    intro a b hne x hx y hy e
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    exact hne (Prod.mk.inj e).1
  complete := by
    intro ⟨a, b⟩
    simp [List.mem_flatMap, Enum.complete]

instance {α β : Type} [Enum α] [Enum β] : Enum (α ⊕ β) where
  elems := (Enum.elems (α := α)).map Sum.inl ++ (Enum.elems (α := β)).map Sum.inr
  nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ e => Sum.inl.inj e) Enum.nodup,
      nodup_map_inj (fun _ _ e => Sum.inr.inj e) Enum.nodup, ?_⟩
    intro x hx y hy e
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    cases e
  complete := by intro x; cases x <;> simp [Enum.complete]

instance {α : Type} [Enum α] : Enum (Option α) where
  elems := none :: (Enum.elems (α := α)).map some
  nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp, nodup_map_inj (fun _ _ e => Option.some.inj e) Enum.nodup⟩
  complete := by intro x; cases x <;> simp [Enum.complete]

noncomputable instance {α : Type} [Enum α] (p : α → Prop) : Enum (Subtype p) :=
  Enum.ofComplete ((Enum.elems (α := α)).filterMap (fun a => if h : p a then some ⟨a, h⟩ else none))
    (by intro ⟨a, h⟩; rw [List.mem_filterMap]; exact ⟨a, Enum.complete a, by simp [h]⟩)

/-- The function f with its value at x replaced by y. -/
noncomputable def update {α β : Type} (f : α → β) (x : α) (y : β) : α → β :=
  fun z => if z = x then y else f z

@[simp] theorem update_same {α β : Type} (f : α → β) (x : α) (y : β) : update f x y x = y := by
  simp [update]
theorem update_ne {α β : Type} (f : α → β) {x z : α} (y : β) (h : z ≠ x) :
    update f x y z = f z := by simp [update, h]
@[simp] theorem update_update {α β : Type} (f : α → β) (x : α) (y y' : β) :
    update (update f x y) x y' = update f x y' := by
  funext z; unfold update; split <;> rfl
@[simp] theorem update_self {α β : Type} (f : α → β) (x : α) : update f x (f x) = f := by
  funext z; unfold update; split
  · subst_vars; rfl
  · rfl

section T
variable {α β γ : Type} [Enum α] [Enum β] [Enum γ]

theorem total_bij (e : α → β) (hinj : ∀ a b, e a = e b → a = b) (hsurj : ∀ b, ∃ a, e a = b)
    (φ : β → Rat) : total (fun a => φ (e a)) = total φ := by
  unfold total
  rw [← lsum_map]
  apply lsum_perm
  rw [List.perm_ext_iff_of_nodup (nodup_map_inj hinj Enum.nodup) Enum.nodup]
  intro b
  simp only [List.mem_map, Enum.complete, true_and, iff_true]
  exact hsurj b

theorem total_prod (φ : α × β → Rat) : total φ = total (fun a => total (fun b => φ (a, b))) := by
  show lsum (List.flatMap _ _) φ = _
  rw [lsum_flatMap]
  exact lsum_congr _ (fun a _ => lsum_map _ _ _)

theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> grind
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> grind
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by unfold ind; grind
theorem ind_or (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by unfold ind; grind
theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]

theorem total_congr {φ ψ : α → Rat} (h : ∀ a, φ a = ψ a) : total φ = total ψ := by rw [funext h]
theorem total_add (φ ψ : α → Rat) : total (fun a => φ a + ψ a) = total φ + total ψ := lsum_add _ _ _
theorem total_mul (c : Rat) (φ : α → Rat) : total (fun a => c * φ a) = c * total φ := lsum_mul _ _ _
theorem total_mono {φ ψ : α → Rat} (h : ∀ a, φ a ≤ ψ a) : total φ ≤ total ψ :=
  lsum_mono _ (fun a _ => h a)
theorem total_zero : total (fun _ : α => (0 : Rat)) = 0 := by simp [total, lsum_const]
theorem total_nonneg {φ : α → Rat} (h : ∀ a, 0 ≤ φ a) : 0 ≤ total φ := by
  have := total_mono (φ := fun _ : α => 0) h
  rwa [total_zero] at this
theorem total_swap (φ : α → β → Rat) :
    total (fun a => total (fun b => φ a b)) = total (fun b => total (fun a => φ a b)) :=
  lsum_swap _ _ _
theorem total_invol (e : α → α) (h : ∀ a, e (e a) = a) (φ : α → Rat) :
    total (fun a => φ (e a)) = total φ :=
  total_bij e (fun a b hab => by rw [← h a, hab, h]) (fun b => ⟨e b, h b⟩) φ

/-- An inequality that holds in every cell of a partition holds overall. -/
theorem total_nonneg_of_cells {Λ : Type} (lab : α → Λ) (φ : α → Rat)
    (h : ∀ l, 0 ≤ total (fun a => ind (lab a = l) * φ a)) : 0 ≤ total φ := by
  let ls : List Λ := dedup ((Enum.elems (α := α)).map lab)
  have e : ∀ a, φ a = lsum ls (fun l => ind (lab a = l) * φ a) := by
    intro a
    have hm : lab a ∈ ls := by
      simp only [ls, mem_dedup, List.mem_map]; exact ⟨a, Enum.complete a, rfl⟩
    have h1 := lsum_indicator (nodup_dedup _) hm
    have h2 : lsum ls (fun l => ind (lab a = l) * φ a)
        = lsum ls (fun l => φ a * (if l = lab a then 1 else 0)) :=
      lsum_congr _ (fun l _ => by unfold ind; grind)
    rw [h2, lsum_mul, h1]; grind
  rw [total_congr e]
  unfold total
  rw [lsum_swap]
  have := lsum_mono ls (φ := fun _ => 0)
    (ψ := fun l => lsum Enum.elems (fun a => ind (lab a = l) * φ a)) (fun l _ => h l)
  rw [lsum_const] at this
  simpa using this

end T
end QueryModel
