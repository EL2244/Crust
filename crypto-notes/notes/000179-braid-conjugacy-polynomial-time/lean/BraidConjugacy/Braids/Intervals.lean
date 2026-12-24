import BraidConjugacy.Braids.Action

/-!
# Braids and loops on an interval of strands

A braid on an interval of strands fixes the loops among the other pegs and every round loop that encloses the interval,
and it maps the loops among its own pegs to each other.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

attribute [local simp] smul_mul' smul_inv'

variable {lo hi lo' hi' i k : ℕ} {β γ : Braid} {x : F} {u w : Word}

/-! ## Generators -/

theorem σ_mem_Br (h : lo ≤ i) (h' : i + 1 < hi) : σ i ∈ Br lo hi := Subgroup.subset_closure ⟨i, ⟨h, h'⟩, rfl⟩

theorem of_mem_Fr (h : lo ≤ i) (h' : i < hi) : (of i : F) ∈ Fr lo hi := Subgroup.subset_closure ⟨i, ⟨h, h'⟩, rfl⟩

@[elab_as_elim] theorem Br_induction {p : ∀ β ∈ Br lo hi, Prop}
    (gen : ∀ i (h : lo ≤ i) (h' : i + 1 < hi), p (σ i) (σ_mem_Br h h'))
    (gen_inv : ∀ i (h : lo ≤ i) (h' : i + 1 < hi), p (σ i) (σ_mem_Br h h') → p (σ i)⁻¹ (inv_mem (σ_mem_Br h h')))
    (one : p 1 (one_mem _)) (mul : ∀ β γ hβ hγ, p β hβ → p γ hγ → p (β * γ) (mul_mem hβ hγ))
    (h : β ∈ Br lo hi) : p β h := by
  refine Subgroup.closure_induction_left (p := p) one ?_ ?_ h
  · rintro _ ⟨i, ⟨a, b⟩, rfl⟩ γ hγ ih
    exact mul _ _ _ _ (gen i a b) ih
  · rintro _ ⟨i, ⟨a, b⟩, rfl⟩ γ hγ ih
    exact mul _ _ _ _ (gen_inv i a b (gen i a b)) ih

@[elab_as_elim] theorem Fr_induction {p : ∀ x ∈ Fr lo hi, Prop}
    (gen : ∀ i (h : lo ≤ i) (h' : i < hi), p (of i) (of_mem_Fr h h')) (one : p 1 (one_mem _))
    (mul : ∀ x y hx hy, p x hx → p y hy → p (x * y) (mul_mem hx hy)) (inv : ∀ x hx, p x hx → p x⁻¹ (inv_mem hx))
    (h : x ∈ Fr lo hi) : p x h :=
  Subgroup.closure_induction (p := p) (by rintro _ ⟨i, ⟨a, b⟩, rfl⟩; exact gen i a b) one mul inv h

/-- Two multiplicative maps that agree on the generators of an interval agree on all its loops. -/
theorem eq_on_Fr (f g : F → F) (hx : x ∈ Fr lo hi) (h : ∀ i, lo ≤ i → i < hi → f (of i) = g (of i))
    (hf : ∀ x y, f (x * y) = f x * f y := by intros; simp [smul_mul', mul_assoc])
    (hg : ∀ x y, g (x * y) = g x * g y := by intros; simp [smul_mul', mul_assoc]) : f x = g x :=
  MonoidHom.eqOn_closure (f := .mk' f hf) (g := .mk' g hg) (Set.forall_mem_image.2 fun i m => h i m.1 m.2) hx

/-- Two multiplicative maps that agree on the generators are equal. -/
theorem eq_on_F (f g : F → F) (x : F) (h : ∀ i, f (of i) = g (of i))
    (hf : ∀ x y, f (x * y) = f x * f y := by intros; simp [smul_mul', mul_assoc])
    (hg : ∀ x y, g (x * y) = g x * g y := by intros; simp [smul_mul', mul_assoc]) : f x = g x :=
  DFunLike.congr_fun (ext_hom (.mk' f hf) (.mk' g hg) h) x

theorem Br_le {H : Subgroup Braid} (h : ∀ i, lo ≤ i → i + 1 < hi → σ i ∈ H) : Br lo hi ≤ H :=
  (Subgroup.closure_le _).2 (by rintro _ ⟨i, ⟨a, b⟩, rfl⟩; exact h i a b)

theorem Fr_le {H : Subgroup F} (h : ∀ i, lo ≤ i → i < hi → of i ∈ H) : Fr lo hi ≤ H :=
  (Subgroup.closure_le _).2 (by rintro _ ⟨i, ⟨a, b⟩, rfl⟩; exact h i a b)

theorem Br_mono (h : lo' ≤ lo) (h' : hi ≤ hi') : Br lo hi ≤ Br lo' hi' :=
  Br_le fun _ _ _ => σ_mem_Br (by omega) (by omega)

theorem Fr_mono (h : lo' ≤ lo) (h' : hi ≤ hi') : Fr lo hi ≤ Fr lo' hi' :=
  Fr_le fun _ _ _ => of_mem_Fr (by omega) (by omega)

/-- There is only one braid on one strand. -/
theorem eq_one_of_mem_Br (h : β ∈ Br lo hi) (h' : hi ≤ lo + 1) : β = 1 :=
  Subgroup.mem_bot.1 (Br_le (fun _ _ _ => by omega) h)

/-! ## Words -/

@[simp] theorem onStrands_nil : OnStrands lo hi [] := fun _ h => nomatch h

@[simp] theorem onStrands_cons {l : ℕ × Bool} :
    OnStrands lo hi (l :: w) ↔ (lo ≤ l.1 ∧ l.1 + 1 < hi) ∧ OnStrands lo hi w := List.forall_mem_cons

@[simp] theorem onStrands_append : OnStrands lo hi (u ++ w) ↔ OnStrands lo hi u ∧ OnStrands lo hi w :=
  List.forall_mem_append

@[simp] theorem onStrands_invRev : OnStrands lo hi (invRev w) ↔ OnStrands lo hi w := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [invRev_cons, onStrands_append, ih, and_comm]; simp [invRev]

@[simp] theorem onStrands_flatten {L : List Word} : OnStrands lo hi L.flatten ↔ ∀ w ∈ L, OnStrands lo hi w :=
  List.forall_mem_flatten

@[simp] theorem onStrands_flatMap {α : Type*} {L : List α} {f : α → Word} :
    OnStrands lo hi (L.flatMap f) ↔ ∀ a ∈ L, OnStrands lo hi (f a) := List.forall_mem_flatMap

theorem OnStrands.mono (hw : OnStrands lo hi w) (h : lo' ≤ lo) (h' : hi ≤ hi') : OnStrands lo' hi' w :=
  fun l hl => ⟨h.trans (hw l hl).1, (hw l hl).2.trans_le h'⟩

theorem OnStrands.mem (h : OnStrands lo hi w) : braid w ∈ Br lo hi := by
  induction w with
  | nil => exact one_mem _
  | cons l w ih =>
    obtain ⟨⟨a, b⟩, h⟩ := onStrands_cons.1 h
    rw [braid_cons]
    cases l.2
    exacts [mul_mem (inv_mem (σ_mem_Br a b)) (ih h), mul_mem (σ_mem_Br a b) (ih h)]

theorem mem_Br_iff : β ∈ Br lo hi ↔ ∃ w, OnStrands lo hi w ∧ braid w = β := by
  refine ⟨fun h => ?_, fun ⟨w, h, e⟩ => e ▸ h.mem⟩
  induction h using Br_induction with
  | gen i a b => exact ⟨[(i, true)], by simp [a, b], by simp [braid_cons]⟩
  | gen_inv i a b => exact ⟨[(i, false)], by simp [a, b], by simp [braid_cons]⟩
  | one => exact ⟨[], by simp, rfl⟩
  | mul _ _ _ _ a b =>
    obtain ⟨⟨u, hu, rfl⟩, v, hv, rfl⟩ := And.intro a b
    exact ⟨u ++ v, by simp [hu, hv], by simp⟩

theorem exists_onStrands (w : Word) : ∃ n, OnStrands 0 n w := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons l w ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + l.1 + 2, onStrands_cons.2 ⟨by omega, h.mono le_rfl (by omega)⟩⟩

theorem exists_mem_Br (β : Braid) : ∃ n, β ∈ Br 0 n := by
  obtain ⟨w, rfl⟩ := braid_surjective β
  exact (exists_onStrands w).imp fun _ h => h.mem

@[elab_as_elim] theorem Braid.induction {p : Braid → Prop} (gen : ∀ i, p (σ i)) (gen_inv : ∀ i, p (σ i) → p (σ i)⁻¹)
    (one : p 1) (mul : ∀ β γ, p β → p γ → p (β * γ)) (β : Braid) : p β := by
  obtain ⟨n, h⟩ := exists_mem_Br β
  induction h using Br_induction with
  | gen i => exact gen i
  | gen_inv i _ _ h => exact gen_inv i h
  | one => exact one
  | mul _ _ _ _ a b => exact mul _ _ a b

theorem braid_flatten (L : List Word) : braid L.flatten = (L.map braid).prod := by induction L <;> simp [*]

/-- The word `w`, repeated `k` times. -/
def powWord (w : Word) (k : ℕ) : Word := (List.replicate k w).flatten

@[simp] theorem braid_powWord : braid (powWord w k) = braid w ^ k := by simp [powWord, braid_flatten]

@[simp] theorem length_powWord : (powWord w k).length = k * w.length := by simp [powWord]

theorem OnStrands.powWord (h : OnStrands lo hi w) (k : ℕ) : OnStrands lo hi (powWord w k) :=
  onStrands_flatten.2 fun _ hw => List.eq_of_mem_replicate hw ▸ h

theorem mk_mem_Fr (h : ∀ l ∈ w, lo ≤ l.1 ∧ l.1 < hi) : mk w ∈ Fr lo hi := by
  induction w with
  | nil => exact one_mem _
  | cons l w ih =>
    obtain ⟨⟨a, b⟩, h⟩ := List.forall_mem_cons.1 h
    rw [mk_cons]
    cases l.2
    exacts [mul_mem (inv_mem (of_mem_Fr a b)) (ih h), mul_mem (of_mem_Fr a b) (ih h)]

theorem mem_Fr_iff : x ∈ Fr lo hi ↔ ∀ l ∈ x.toWord, lo ≤ l.1 ∧ l.1 < hi := by
  refine ⟨fun h => ?_, fun h => mk_toWord (x := x) ▸ mk_mem_Fr h⟩
  induction h using Fr_induction with
  | gen i a b => exact fun l hl => by rw [List.mem_singleton.1 hl]; exact ⟨a, b⟩
  | one => exact fun _ h => nomatch h
  | mul x y _ _ a b => exact fun l hl => (List.mem_append.1 ((toWord_mul_sublist x y).subset hl)).elim (a l) (b l)
  | inv x _ a =>
    intro l hl
    rw [toWord_inv, invRev, List.mem_reverse, List.mem_map] at hl
    obtain ⟨l, hl, rfl⟩ := hl
    exact a l hl

/-! ## Round loops -/

@[simp] theorem length_aroundWord : (aroundWord lo hi).length = hi - lo := by simp [aroundWord]

theorem mem_aroundWord {l : ℕ × Bool} : l ∈ aroundWord lo hi ↔ lo ≤ l.1 ∧ l.1 < hi ∧ l.2 = true := by
  obtain ⟨i, _ | _⟩ := l <;> simp [aroundWord, List.mem_range'_1]
  omega

theorem isReduced_of_positive (h : ∀ l ∈ w, l.2 = true) : FreeGroup.IsReduced w :=
  List.Pairwise.isChain (List.pairwise_of_forall_mem_list fun a ha b hb (_ : a.1 = b.1) => (h a ha).trans (h b hb).symm)

@[simp] theorem toWord_around : (around lo hi).toWord = aroundWord lo hi :=
  (isReduced_of_positive fun _ h => (mem_aroundWord.1 h).2.2).reduce_eq

theorem around_eq_one (h : hi ≤ lo) : around lo hi = 1 := by
  rw [around, aroundWord, Nat.sub_eq_zero_of_le h]; rfl

theorem around_ne_one (h : lo < hi) : around lo hi ≠ 1 := fun e => by
  have := congrArg (·.toWord.length) e
  simp only [toWord_around, length_aroundWord, toWord_one, List.length_nil] at this
  omega

@[simp] theorem around_self : around lo lo = 1 := around_eq_one le_rfl

@[simp] theorem around_succ_self : around i (i + 1) = of i := by
  rw [around, aroundWord, Nat.add_sub_cancel_left]; rfl

theorem around_mul_around (h : lo ≤ k) (h' : k ≤ hi) : around lo k * around k hi = around lo hi := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h'
  simp only [around, aroundWord, mul_mk, ← List.map_append, Nat.add_sub_cancel_left, List.range'_append_1]
  rw [Nat.add_assoc, Nat.add_sub_cancel_left]

theorem around_succ (h : lo ≤ hi) : around lo (hi + 1) = around lo hi * of hi := by
  rw [← around_mul_around h hi.le_succ, around_succ_self]

theorem around_eq_of_mul (h : lo < hi) : around lo hi = of lo * around (lo + 1) hi := by
  rw [← around_mul_around lo.le_succ h, around_succ_self]

theorem around_mem_Fr (h : lo' ≤ lo) (h' : hi ≤ hi') : around lo hi ∈ Fr lo' hi' :=
  mk_mem_Fr fun _ hl => by have := mem_aroundWord.1 hl; omega

/-! ## What a braid fixes -/

theorem smul_eq_self_of_mem_Br (hβ : β ∈ Br lo hi) (h : ∀ i, lo ≤ i → i + 1 < hi → σ i • x = x) : β • x = x :=
  Br_le (H := MulAction.stabilizer Braid x) h hβ

theorem smul_of_of_outside (hβ : β ∈ Br lo hi) (h : i < lo ∨ hi ≤ i) : β • (of i : F) = of i :=
  smul_eq_self_of_mem_Br hβ fun j _ _ => by rw [σ_smul_of, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem smul_eq_self_of_disjoint (hβ : β ∈ Br lo hi) (hx : x ∈ Fr lo' hi') (h : hi' ≤ lo ∨ hi ≤ lo') : β • x = x :=
  eq_on_Fr (β • ·) (·) hx fun _ _ _ => smul_of_of_outside hβ (by omega)

/-- A generator fixes every round loop that does not separate its two strands. -/
theorem σ_smul_around (h : i + 1 ≠ lo) (h' : i + 1 ≠ hi) : σ i • around lo hi = around lo hi := by
  have far {a b : ℕ} (h : b ≤ i ∨ i + 2 ≤ a) : σ i • around a b = around a b :=
    smul_eq_self_of_disjoint (σ_mem_Br le_rfl (Nat.lt_succ_self _)) (around_mem_Fr le_rfl le_rfl) h
  by_cases out : hi ≤ i ∨ i + 2 ≤ lo
  · exact far out
  rw [← around_mul_around (k := i) (by omega) (by omega), around_eq_of_mul (lo := i) (hi := hi) (by omega),
    around_eq_of_mul (lo := i + 1) (by omega)]
  simp [far, σ_smul_of, mul_assoc]

theorem smul_around (hβ : β ∈ Br lo hi) (h : lo' ≤ lo) (h' : hi ≤ hi') : β • around lo' hi' = around lo' hi' :=
  smul_eq_self_of_mem_Br hβ fun _ _ _ => σ_smul_around (by omega) (by omega)

theorem smul_mem_Fr (hβ : β ∈ Br lo hi) (hx : x ∈ Fr lo hi) : β • x ∈ Fr lo hi := by
  have of_gens {β : Braid} {x} (h : ∀ j, lo ≤ j → j < hi → β • (of j : F) ∈ Fr lo hi) (hx : x ∈ Fr lo hi) :
      β • x ∈ Fr lo hi := Fr_le (H := (Fr lo hi).comap (MulDistribMulAction.toMonoidHom F β)) h hx
  induction hβ using Br_induction generalizing x with
  | gen i a b =>
    have h₁ : (of i : F) ∈ Fr lo hi := of_mem_Fr a (by omega)
    have h₂ : (of (i + 1) : F) ∈ Fr lo hi := of_mem_Fr (by omega) b
    refine of_gens (fun j c d => ?_) hx
    rw [σ_smul_of]
    split_ifs
    exacts [mul_mem (mul_mem h₁ h₂) (inv_mem h₁), h₁, of_mem_Fr c d]
  | gen_inv i a b =>
    have h₁ : (of i : F) ∈ Fr lo hi := of_mem_Fr a (by omega)
    have h₂ : (of (i + 1) : F) ∈ Fr lo hi := of_mem_Fr (by omega) b
    refine of_gens (fun j c d => ?_) hx
    rw [σ_inv_smul_of]
    split_ifs
    exacts [h₂, mul_mem (mul_mem (inv_mem h₂) h₁) h₂, of_mem_Fr c d]
  | one => rwa [one_smul]
  | mul _ _ _ _ a b => rw [mul_smul]; exact a (b hx)

/-- A braid on an interval is determined by what it does to the generators of that interval. -/
theorem Br.ext (hβ : β ∈ Br lo hi) (hγ : γ ∈ Br lo hi) (h : ∀ i, lo ≤ i → i < hi → β • (of i : F) = γ • of i) :
    β = γ := Braid.ext fun i => by
  by_cases out : i < lo ∨ hi ≤ i
  · rw [smul_of_of_outside hβ out, smul_of_of_outside hγ out]
  · exact h i (by omega) (by omega)

/-- Braids on disjoint intervals commute. -/
theorem commute_of_disjoint (hβ : β ∈ Br lo hi) (hγ : γ ∈ Br lo' hi') (h : hi' ≤ lo ∨ hi ≤ lo') : Commute β γ := by
  refine Braid.ext fun i => ?_
  rw [mul_smul, mul_smul]
  by_cases a : i < lo ∨ hi ≤ i
  · rw [smul_of_of_outside hβ a]
    by_cases b : i < lo' ∨ hi' ≤ i
    · rw [smul_of_of_outside hγ b, smul_of_of_outside hβ a]
    · exact smul_eq_self_of_disjoint hβ (smul_mem_Fr hγ (of_mem_Fr (by omega) (by omega))) h
  · rw [smul_of_of_outside hγ (by omega),
      smul_eq_self_of_disjoint hγ (smul_mem_Fr hβ (of_mem_Fr (by omega) (by omega))) h.symm]

/-- The braid relation. -/
theorem σ_braid (i : ℕ) : σ i * σ (i + 1) * σ i = σ (i + 1) * σ i * σ (i + 1) := Braid.ext fun j => by
  have : j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ (j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i + 1 + 1) := by omega
  have ne : i + 1 + 1 ≠ i := by omega
  rcases this with h | h | h | h <;> simp [mul_smul, σ_smul_of, mul_assoc, ne, ne.symm, h]

end BraidConjugacy
