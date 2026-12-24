import ShiftConjugacy.Obstruction.Swap
/-!
# The sign-gyration number of a conjugacy between graphs

It is additive under composition, and it is 0 for a conjugacy that only renames the edges. This second fact is what
will make the number of a step RS → SR depend on the matrices alone.
-/
namespace ShiftConjugacy.SignGyration
open Finset Classical SymbolicDynamics.FullShift
variable {E F K : Type} [Edges E] [Edges F] [Edges K] {G : Finset E} {H : Finset F} {n n' : E → ℕ} {k : ℕ}

/-! ## The names of the edges do not matter -/

/-- Two namings that put the edges in the same order give the same base points and the same order of orbits. -/
theorem signGyration_of_no_inversion (hn : Set.InjOn (label n) G) (hn' : Set.InjOn (label n') G)
    (h : ∀ a ∈ G, ∀ b ∈ G, label n a < label n b → ¬ label n' b < label n' a) :
    signGyration k (cycles G) (reading n) (reading n') = 0 := by
  have same {a b} (ha : a ∈ G) (hb : b ∈ G) : label n a < label n b ↔ label n' a < label n' b :=
    ⟨fun l => lt_of_le_of_ne (not_lt.1 (h a ha b hb l)) fun e => ne_of_lt l (congrArg _ (hn' ha hb e)),
      fun l => lt_of_le_of_ne (not_lt.1 (h b hb a ha · l)) fun e => ne_of_lt l (congrArg _ (hn ha hb e))⟩
  refine signGyration_of_same_order (reads_reading hn) (reads_reading hn') fun j x hx y hy =>
    map_lt_map_congr _ fun s => ?_
  have hx := ((mem_cycles.1 hx).1 s).1
  have hy := ((mem_cycles.1 hy).1 s).1
  exact ⟨same hx hy, same hy hx⟩

/-- Finitely many things in order can be given integer ranks. -/
theorem exists_rank {α L : Type} [LinearOrder L] (s : Finset α) (f : α → L) :
    ∃ r : α → ℤ, ∀ a ∈ s, ∀ b ∈ s, f a < f b ↔ r a < r b := by
  refine ⟨fun a => ∑ c ∈ s, if f c < f a then 1 else 0, fun a ha b _ => ?_⟩
  have mono {a b} (h : f a ≤ f b) c (_ : c ∈ s) : (if f c < f a then 1 else 0 : ℤ) ≤ if f c < f b then 1 else 0 := by
    split_ifs with h1 h2 <;> first | omega | exact absurd (h1.trans_le h) h2
  exact ⟨fun h => sum_lt_sum (mono h.le) ⟨a, ha, by simp [h]⟩, lt_imp_lt_of_le_imp_le fun h => sum_le_sum (mono h)⟩

/-- Undoing an inversion brings one ranking closer to another. -/
theorem sum_sq_swap_lt {α : Type} {s : Finset α} {r r' : α → ℤ} {a b : α} (ha : a ∈ s) (hb : b ∈ s) (lt : r a < r b)
    (gt : r' b < r' a) : ∑ e ∈ s, (r (Equiv.swap a b e) - r' e) ^ 2 < ∑ e ∈ s, (r e - r' e) ^ 2 := by
  have gain := sum_eq_add_of_mem (f := fun e => (r e - r' e) ^ 2 - (r (Equiv.swap a b e) - r' e) ^ 2) a b ha hb
    (fun e => lt.ne (congrArg r e)) fun e _ h => by rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2, sub_self]
  rw [sum_sub_distrib, Equiv.swap_apply_left, Equiv.swap_apply_right] at gain
  nlinarith [mul_pos (sub_pos.2 lt) (sub_pos.2 gt)]

/-- Two namings can disagree only about the order of parallel edges. -/
theorem parallel_of_inversion {a b : E} (lt : label n a < label n b) (gt : label n' b < label n' a) : Parallel a b := by
  simp only [label, List.cons_lt_cons_iff] at lt gt
  exact ⟨by grind, by grind⟩

theorem isSwap_swap {a b : E} (ha : a ∈ G) (hb : b ∈ G) (parallel : Parallel a b) : IsSwap G (Equiv.swap a b) where
  mem he := by rw [Equiv.swap_apply_def]; split_ifs <;> assumption
  parallel e := by rw [Equiv.swap_apply_def]; unfold Parallel at parallel ⊢; split_ifs <;> simp_all only [and_self]
  twice := Equiv.swap_apply_self a b

/-- **The sign-gyration number between two namings is 0.** Sort the first into the second by swaps of parallel edges.
The induction is on the squared distance between the two rankings of the edges. -/
theorem signGyration_renaming (hn : Set.InjOn (label n) G) (hn' : Set.InjOn (label n') G) :
    signGyration k (cycles G) (reading n) (reading n') = 0 := by
  obtain ⟨r, hr⟩ := exists_rank G (label n)
  obtain ⟨r', hr'⟩ := exists_rank G (label n')
  obtain ⟨N, near⟩ : ∃ N : ℕ, ∑ e ∈ G, (r e - r' e) ^ 2 < N := ⟨(∑ e ∈ G, (r e - r' e) ^ 2).toNat + 1, by omega⟩
  induction N generalizing n r with
  | zero => exact absurd near (not_lt.2 (sum_nonneg fun _ _ => sq_nonneg _))
  | succ N ih =>
    obtain ⟨a, ha, b, hb, lt, gt⟩ | sorted :=
      _root_.em (∃ a ∈ G, ∃ b ∈ G, label n a < label n b ∧ label n' b < label n' a)
    case inr => exact signGyration_of_no_inversion hn hn' fun a ha b hb lt gt => sorted ⟨a, ha, b, hb, lt, gt⟩
    have hπ := isSwap_swap ha hb (parallel_of_inversion lt gt)
    have nearer := sum_sq_swap_lt ha hb ((hr a ha b hb).1 lt) ((hr' b hb a ha).1 gt)
    generalize ⇑(Equiv.swap a b) = π at hπ nearer
    have swapped e : label (n ∘ π) e = label n (π e) := by rw [label, label, (hπ.parallel e).1, (hπ.parallel e).2]; rfl
    have hm : Set.InjOn (label (n ∘ π)) G := fun e he f hf h =>
      hπ.twice.injective (hn (hπ.mem he) (hπ.mem hf) (by rwa [← swapped, ← swapped]))
    have first : signGyration k (cycles G) (reading n) (reading (n ∘ π)) = 0 := by
      rw [← hπ.signGyration_eq_zero (reads_reading hn) k]
      exact congrArg _ (funext fun x => funext fun s => swapped _)
    have rest : signGyration k (cycles G) (reading (n ∘ π)) (reading n') = 0 :=
      ih hm (fun e => r (π e)) (fun e he f hf => by rw [swapped, swapped]; exact hr _ (hπ.mem he) _ (hπ.mem hf))
        (nearer.trans_le (by omega))
    rw [← signGyration_add (reads_reading hn) (reads_reading hm) (reads_reading hn'), first, rest, add_zero]

/-! ## Conjugacies -/

/-- A bijection between the paths of two graphs that commutes with the shift. -/
structure Recodes (G : Finset E) (H : Finset F) (h : (ℤ → E) → ℤ → F) : Prop where
  map_shift : ∀ i x, h (shift i x) = shift i (h x)
  bij : Set.BijOn h {x | IsPath G x} {y | IsPath H y}

/-- The sign-gyration number modulo k of the conjugacy `h`: each periodic path is read as it is, and as its image. -/
noncomputable def recodingClass (k : ℕ) (G : Finset E) (h : (ℤ → E) → ℤ → F) : ZMod k :=
  signGyration k (cycles G) (reading name) (reading name ∘ h)

namespace Recodes
variable {J : Finset K} {h : (ℤ → E) → ℤ → F} {h' : (ℤ → F) → ℤ → K}

theorem comp (r : Recodes G H h) (r' : Recodes H J h') : Recodes G J (h' ∘ h) :=
  ⟨fun i x => by simp only [Function.comp, r.map_shift, r'.map_shift], r'.bij.comp r.bij⟩

theorem reads (r : Recodes G H h) (j : ℕ) : Reads j (cycles G j) (reading name ∘ h) :=
  reads_cycles (f := reading name ∘ h) (fun i x => congrArg (reading name) (r.map_shift i x))
    (fun _ hx _ hy e => r.bij.injOn hx hy (funext fun s => label_injective (congrFun e s))) j

theorem bijOn_cycles (r : Recodes G H h) (j : ℕ) : Set.BijOn h (cycles G j) (cycles H j) := by
  have period {x} (hx : IsPath G x) : Period (h x) j ↔ Period x j :=
    period_congr fun i => by rw [← r.map_shift]; exact r.bij.injOn.eq_iff (hx.shift i) hx
  refine ⟨fun x hx => ?_, fun x hx y hy => r.bij.injOn (mem_cycles.1 hx).1 (mem_cycles.1 hy).1, fun y hy => ?_⟩
  · obtain ⟨hx, p⟩ := mem_cycles.1 hx
    exact mem_cycles.2 ⟨r.bij.mapsTo hx, (period hx).2 p⟩
  · obtain ⟨hy, p⟩ := mem_cycles.1 hy
    obtain ⟨x, hx, rfl⟩ := r.bij.surjOn hy
    exact ⟨x, mem_cycles.2 ⟨hx, (period hx).1 p⟩, rfl⟩

/-- **The numbers add under composition.** -/
theorem class_comp (r : Recodes G H h) (r' : Recodes H J h') :
    recodingClass k G (h' ∘ h) = recodingClass k G h + recodingClass k H h' := by
  rw [recodingClass, ← signGyration_add (reads_reading label_injective.injOn) r.reads (r.comp r').reads]
  exact congrArg _ (signGyration_bijOn h (fun j _ => r.bijOn_cycles j) (fun _ _ _ => rfl) fun _ _ _ => rfl)

end Recodes

/-- A bijection between the edges of two graphs that keeps their ends. -/
structure Renames (G : Finset E) (H : Finset F) (φ : E → F) : Prop where
  bij : Set.BijOn φ G H
  parallel : ∀ {e}, e ∈ G → Parallel (φ e) e

variable {φ : E → F}

theorem Renames.recodes (r : Renames G H φ) : Recodes G H (φ ∘ ·) := by
  refine ⟨fun _ _ => rfl, fun x hx => IsPath.parallel hx fun s => ⟨r.bij.mapsTo (hx s).1, r.parallel (hx s).1⟩,
    fun x hx y hy e => funext fun s => r.bij.injOn (hx s).1 (hy s).1 (congrFun e s), fun y hy => ?_⟩
  choose x hx e using fun s => r.bij.surjOn (hy s).1
  exact ⟨x, IsPath.parallel hy fun s => ⟨hx s, e s ▸ (r.parallel (hx s)).imp Eq.symm Eq.symm⟩, funext e⟩

/-- **Renaming the edges has number 0.** -/
theorem Renames.class_eq_zero (r : Renames G H φ) : recodingClass k G (φ ∘ ·) = 0 := by
  have labels {e} (he : e ∈ G) : label (name ∘ φ) e = label name (φ e) := by
    rw [label, label, (r.parallel he).1, (r.parallel he).2]; rfl
  rw [← signGyration_renaming (k := k) (G := G) label_injective.injOn (n' := name ∘ φ)
    fun e he f hf h => r.bij.injOn he hf (label_injective (by rwa [← labels he, ← labels hf]))]
  exact signGyration_bijOn id (fun _ _ => Set.bijOn_id _) (fun _ _ _ => rfl)
    fun j x hx => funext fun s => labels ((mem_cycles.1 hx).1 s).1

end ShiftConjugacy.SignGyration
