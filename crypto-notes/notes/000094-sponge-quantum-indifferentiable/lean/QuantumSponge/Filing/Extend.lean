import QuantumSponge.Filing.OnePath
import QuantumSponge.Filing.Answers

/-! # Extending a path by one block (Lemma 9.6)

Decompressing the database at the input that extends `p` by `m` is nearly the same as omitting the projection at the longer path. -/

noncomputable section
namespace QuantumSponge.Setting
open Matrix Finset Shared.Quantum
variable {Φ Z M Ω X G : Type} (S : Setting Φ Z M Ω X G) [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
  [Nonempty X] [Fintype G] [DecidableEq G] [Inhabited G]

/-- `I` is good, and in it the input `x` extends `p` by `m`. -/
def Extends (p : List M) (m : M) (x : Ω) (I : Finset (Ω × X)) : Prop := S.Good I ∧ S.Leads I p m x

/-- Moreover the answer at `x`, if there is one, leads no further. -/
def EndsAt (p : List M) (m : M) (x : Ω) (I : Finset (Ω × X)) : Prop := S.Extends p m x I ∧ Childless (S.Has (S.file I).1) (p ++ [m])

variable {S} {p : List M} {m : M} {x : Ω} {z : Z} {I J : Finset (Ω × X)} {w : X} {t : ℕ}

theorem Extends.reaches (h : S.Extends p m x I) : S.Reaches I (p ++ [m]) w ↔ (x, w) ∈ I :=
  reaches_snoc.trans ⟨fun ⟨_, leads, mem⟩ => leads.input_unique h.1.isDatabase h.2 ▸ mem, fun mem => ⟨x, h.2, mem⟩⟩

theorem Extends.has (point : S.prim.point z = .inl x) (h : S.Extends p m x I) : S.Has (S.file I).1 (p ++ [m]) ↔ S.prim.Defined z I := by
  simp only [has_file h.1.isDatabase, h.reaches, IdealOracle.Defined, S.prim.entry_forward point]

/-- The way to `p` does not use the entry that extends it. -/
theorem Extends.reaches_forget (point : S.prim.point z = .inl x) (h : S.Extends p m x I) {p' : List M} {s : X} (hs : S.Reaches I p' s)
    (short : p'.length ≤ p.length) : S.Reaches (S.prim.forget z I) p' s := by
  induction hs with
  | nil => exact .nil
  | snoc hs hp mem ih =>
    rw [List.length_append] at short
    refine .snoc (ih (by omega)) hp (h.1.isDatabase.mem_forget.2 ⟨mem, fun a e => ?_⟩)
    rw [S.prim.entry_forward point] at e
    obtain ⟨rfl, -⟩ := h.1.edge_unique h.2 ⟨hp, _, hs, congrArg Prod.fst e⟩
    exact Nat.not_succ_le_self _ short

theorem Extends.endsAt_forget (point : S.prim.point z = .inl x) (h : S.Extends p m x I) : S.EndsAt p m x (S.prim.forget z I) :=
  have h' : S.Extends p m x (S.prim.forget z I) :=
    ⟨h.1.mono (S.prim.forget_subset z I), h.2.1, h.2.2.imp fun _ hs => ⟨h.reaches_forget point hs.1 le_rfl, hs.2⟩⟩
  ⟨h', fun _ child => h.1.isDatabase.not_defined_forget ((h'.has point).1 (prefixClosed_file h'.1.isDatabase _ _ child))⟩

/-- Forgetting the entry of a leaf empties its place in the table, and changes nothing else. -/
theorem EndsAt.file_forget (point : S.prim.point z = .inl x) (hq : p ++ [m] ∈ S.paths) (h : S.EndsAt p m x I) :
    put ⟨_, hq⟩ (S.file I) none = S.file (S.prim.forget z I) := by
  have db := h.1.1.isDatabase
  have h' := (h.1.endsAt_forget point).1
  have sub := S.prim.forget_subset z I
  have kept {e : Ω × X} : e ∈ S.prim.forget z I ↔ e ∈ I ∧ e.1 ≠ x := by
    simp only [db.mem_forget, S.prim.entry_forward point]
    exact and_congr_right' ⟨fun h eq => h e.2 (Prod.ext eq rfl), fun h _ eq => h (congrArg Prod.fst eq)⟩
  have parent {p' s m' w} (hs : S.Reaches I p' s) (hp : p' ++ [m'] ∈ S.paths) (mem : (S.input s m', w) ∈ I) : p' ≠ p ++ [m] :=
    fun e => h.2 m' ((has_file db).2 ⟨w, e ▸ .snoc hs hp mem⟩)
  have old {p' s} (hs : S.Reaches I p' s) (ne : p' ≠ p ++ [m]) : S.Reaches (S.prim.forget z I) p' s := by
    induction hs with
    | nil => exact .nil
    | snoc hs hp mem ih =>
      refine .snoc (ih (parent hs hp mem)) hp (kept.2 ⟨mem, fun e => ne ?_⟩)
      obtain ⟨rfl, rfl⟩ := h.1.1.edge_unique h.1.2 ⟨hp, _, hs, e⟩
      rfl
  refine Prod.ext (funext fun q => ?_) (Finset.ext fun e => mem_file.trans (Iff.trans ⟨?_, ?_⟩ mem_file.symm))
  · by_cases e : q = ⟨_, hq⟩
    · rw [e, put_apply]
      exact by_contra fun ne => db.not_defined_forget ((h'.has point).1 ((has_coe (p := ⟨_, hq⟩)).2 (Ne.symm ne)))
    · refine (Function.update_of_ne e _ _).trans (Option.ext fun s => ?_)
      rw [file_eq_some db, file_eq_some (db.mono sub)]
      exact ⟨fun hs => old hs fun eq => e (Subtype.ext eq), fun hs => hs.mono sub⟩
  · exact fun ⟨mem, off⟩ => ⟨kept.2 ⟨mem, fun eq => off ⟨p, m, eq ▸ h.1.2⟩⟩, fun on => off (on.mono sub)⟩
  · refine fun ⟨mem, off⟩ => ⟨sub mem, fun ⟨p', m', hp, s, hs, eq⟩ => off ⟨p', m', hp, s, old hs (parent (w := e.2) hs hp ?_), eq⟩⟩
    rw [eq]; exact sub mem

theorem respectsFibres_endsAt (point : S.prim.point z = .inl x) (hq : p ++ [m] ∈ S.paths) :
    RespectsFibres (S.prim.forget z) (put ⟨_, hq⟩ · none) (S.EndsAt p m x) S.file where
  idem := S.prim.forget_forget z
  idem' _ := put_put
  closed _ h := h.1.endsAt_forget point
  inj _ _ h h' := file_injective h.1.1.isDatabase h'.1.1.isDatabase
  comm _ h := h.file_forget point hq

theorem extensions_put (q : S.paths) (y : S.Table) : extensions (put q · none) (put q y none) = univ.image fun w => put q y (some w) := by
  ext y'
  simp only [mem_extensions, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨e, ne⟩
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 fun h : y'.1 q = none => ne ((put_eq_self.2 h).symm.trans e)
    exact ⟨w, by rw [← put_put (x := y) (o := none), ← e, put_put, put_eq_self, hw]⟩
  · rintro ⟨w, rfl⟩
    exact ⟨put_put, fun e => by simpa using congrArg (·.1 q) e⟩

/-- What `write` does at a leaf, or at a path that is not on file, is to decompress its place in the table. -/
theorem atPath_prepare (q : S.paths) (y : Ket S.Table) :
    atPath q (prepare True) y = mask (fun x => put q x none ≠ x) (compressAlong (put q · none) *ᵥ y) := by
  funext x
  cases e : x.1 q with
  | none => simp [atPath, mask, put_eq_self, e]
  | some w =>
    have ne : put q x none ≠ x := by simp [put_eq_self, e]
    have inj : (fun w => put q x (some w)).Injective := fun _ _ e => by simpa using congrArg (·.1 q) e
    rw [mask_pos (E := fun x => put q x none ≠ x) ne,
      compressAlong_mulVec_extension (fun _ => put_put) _ (mem_extensions_self (f := (put q · none)) ne), ← Complex.ofReal_pow,
      extensionAmp_sq, extensionAmp, extensions_put, card_image_of_injective _ inj, sum_image inj.injOn, atPath, e]
    refine (congrFun (prepare_mulVec True fun o => y (put q x o)) w).trans ?_
    simp [put_eq_self.2 e, add_sub_assoc]

theorem EndsAt.mostlyKept (small : SmallLoad X G t) (point : S.prim.point z = .inl x) (hq : p ++ [m] ∈ S.paths) (h : S.EndsAt p m x J)
    (new : ¬S.prim.Defined z J) (size : #J ≤ t) :
    MostlyKept (S.prim.forget z) (put ⟨_, hq⟩ · none) (S.EndsAt p m x) S.file (1.02 * tau G t) J := by
  refine Setting.mostlyKept small h.1.1.isDatabase new size ?_ (univ.filter fun w => S.inner w ∈ S.innerParts J)
    ((S.card_inner_mem _).trans (Nat.mul_le_mul_right _ (card_innerParts_le.trans (by omega)))) fun w fresh db => ?_
  · have empty := h.file_forget point hq
    rw [IdealOracle.forget_of_not_defined new] at empty
    rw [← empty, extensions_put]
    exact card_image_le
  · rw [S.prim.entry_forward point] at db ⊢
    obtain ⟨good, stops⟩ := h.1.1.insert_fresh h.1.2 db (by simpa using fresh)
    exact ⟨⟨good, h.1.2.mono (subset_insert _ _)⟩, fun m' child => ((has_file db).1 child).elim (stops m')⟩

/-- **Lemma 9.6.** A fresh answer in the database is, up to √(2.68 τ), the uniform superposition in the register of the new path. -/
theorem extend_error (small : SmallLoad X G t) (point : S.prim.point z = .inl x) {h : Ket (Finset (Ω × X))}
    (valid : ValidAlong (S.prim.forget z) h) (size : ∀ I, h I ≠ 0 → #I ≤ t) :
    normSq (S.write p *ᵥ rewrite (S.Extends p m x) S.file h -
        S.write (p ++ [m]) *ᵥ rewrite (S.Extends p m x) S.file (S.prim.compress z *ᵥ h)) ≤
      2.68 * tau G t * outcomeProb h fun I => S.Extends p m x (S.prim.forget z I) := by
  have pos := mul_nonneg (tau_nonneg (G := G) (t := t)) (outcomeProb_nonneg h fun I => S.Extends p m x (S.prim.forget z I))
  by_cases hq : p ++ [m] ∈ S.paths
  swap
  · have zero (g) : mask (S.Extends p m x) g = 0 := mask_eq_zero fun _ _ h => hq h.2.1
    simp only [rewrite, zero, mulVec_zero, sub_self, normSq_zero]
    linarith
  let q : S.paths := ⟨_, hq⟩
  set h' := S.prim.compress z *ᵥ h with hh'
  -- The answer at `x` either ends the path or, by accident, leads on.
  let On (I) := S.Extends p m x I ∧ ¬Childless (S.Has (S.file I).1) q
  have split (g) : rewrite (S.Extends p m x) S.file g = rewrite (S.EndsAt p m x) S.file g + rewrite On S.file g := by
    simp only [rewrite, ← mulVec_add]
    rw [← mask_add_not (fun I => Childless (S.Has (S.file I).1) q) (mask _ g), mask_mask, mask_mask]
    exact congrArg _ (congrArg₂ _ (mask_congr fun _ _ => and_comm) (mask_congr fun _ _ => and_comm))
  have on {g y} (hy : rewrite On S.file g y ≠ 0) : S.Fits q y ∧ ¬Childless (S.Has y.1) q := by
    obtain ⟨I, hI, -, rfl⟩ := exists_of_rewrite_ne_zero hy
    have closed := prefixClosed_file hI.1.1.isDatabase
    exact ⟨⟨closed, by_contra fun no => hI.2 fun _ child => no (closed _ _ child)⟩, hI.2⟩
  -- If it leads on, neither path is a leaf.
  have same : S.write p *ᵥ rewrite On S.file h = S.write q *ᵥ rewrite On S.file h := mulVec_congr fun y hy k =>
    (write_eq_write_nil (.inl fun leaf => leaf m (on hy).1.2)).trans (write_eq_write_nil (.inl (on hy).2)).symm
  have ends : S.write p *ᵥ rewrite (S.EndsAt p m x) S.file h =
      S.write q *ᵥ atPath q (prepare True) (rewrite (S.EndsAt p m x) S.file h) := by
    refine (mulVec_congr fun y hy k => ?_).trans (mulVec_atPath _ _).symm
    obtain ⟨I, hI, -, rfl⟩ := exists_of_rewrite_ne_zero hy
    rw [write_eq_sum (q := q), eq_true (⟨hI.2, by simp [q]⟩ : Childless (S.Has (S.file I).1) q ∧ q.val ≠ p)]
    · rfl
    · intro w p' _
      simp only [Childless, has_put, not_or]
      exact ⟨fun h => ⟨fun m' => (h m').2, fun e => (h m).1 (by rw [e])⟩, fun h m' => ⟨fun e => h.2 (List.append_inj' e rfl).1, h.1 m'⟩⟩
  let Δ := atPath q (prepare True) (rewrite (S.EndsAt p m x) S.file h) - rewrite (S.EndsAt p m x) S.file h'
  have answered {y} (hy : rewrite (S.EndsAt p m x) S.file h' y ≠ 0) : S.Fits q y ∧ Childless (S.Has y.1) q := by
    obtain ⟨I, hI, ne, rfl⟩ := exists_of_rewrite_ne_zero hy
    exact ⟨⟨prefixClosed_file hI.1.1.isDatabase, (hI.1.has point).2 <|
      by_contra fun new => ne (IdealOracle.compress_mulVec_of_not_defined valid hI.1.1.isDatabase new)⟩, hI.2⟩
  have leaf {y} (hy : Δ y ≠ 0) : S.Fits q y ∧ Childless (S.Has y.1) q := by
    by_cases zero : rewrite (S.EndsAt p m x) S.file h' y = 0
    swap
    · exact answered zero
    simp only [Δ, Pi.sub_apply, zero, sub_zero] at hy
    obtain ⟨y₀, w, hy₀, rfl⟩ := exists_of_atPath_ne_zero hy
    obtain ⟨I, ⟨⟨good, -, s, hs, -⟩, childless⟩, -, rfl⟩ := exists_of_rewrite_ne_zero hy₀
    refine ⟨⟨fun p' m' has => has_put.2 (.inr ?_), has_put.2 (.inl rfl)⟩, fun m' has =>
      childless m' ((has_put.1 has).resolve_left (by simp))⟩
    rcases has_put.1 has with e | has
    · rw [(List.append_inj' e rfl).1]; exact (has_file good.isDatabase).2 ⟨s, hs⟩
    · exact prefixClosed_file good.isDatabase _ _ has
  have isDefect : Δ = mask (fun y => put q y none ≠ y) (defect (S.prim.forget z) (put q · none) (S.EndsAt p m x) S.file h) := by
    rw [defect, mask_sub, ← atPath_prepare, mask_eq_self (ψ := rewrite (S.EndsAt p m x) S.file (compressAlong (S.prim.forget z) *ᵥ h))]
    exacts [rfl, fun y hy e => has_coe.1 (answered hy).1.2 (put_eq_self.1 e)]
  have apart : braket Δ (rewrite On S.file (h' - h)) = 0 := sum_eq_zero fun y _ => by_contra fun ne =>
    (on (right_ne_zero_of_mul ne)).2 (leaf (star_ne_zero.1 (left_ne_zero_of_mul ne))).2
  have estimate := ((respectsFibres_endsAt point hq).defect_le (mul_nonneg (by norm_num) tau_nonneg) valid fun I hI ends =>
    ends.mostlyKept small point hq (IdealOracle.isDatabase_forget.1 ends.1.1.isDatabase).not_defined_forget
      ((card_le_card (S.prim.forget_subset z I)).trans (size I hI))).1
  calc _ = normSq (S.write q *ᵥ (Δ - rewrite On S.file (h' - h))) := by
        rw [split, split, mulVec_add, same, ends]
        simp only [Δ, q, rewrite, mask_sub, mulVec_sub, mulVec_add]
        congr 1; abel
    _ ≤ normSq (Δ - rewrite On S.file (h' - h)) := norm₂_le_norm₂.1 (norm_write_le fun y hy => by
        by_cases zero : Δ y = 0
        exacts [(on (g := h' - h) (by simpa [zero] using hy)).1, (leaf zero).1])
    _ = normSq Δ + normSq (rewrite On S.file (h' - h)) := by rw [normSq_sub Δ, apart]; simp
    _ ≤ 2.62 * (1.02 * tau G t * outcomeProb h fun I => S.EndsAt p m x (S.prim.forget z I)) := by
        refine le_trans (add_le_add (by rw [isDefect, normSq_mask]) ?_) estimate
        exact (normSq_rewrite_le fun _ _ h h' => file_injective h.1.1.isDatabase h'.1.1.isDatabase).trans
          (outcomeProb_mono _ fun I (hI : On I) => ⟨hI.1.endsAt_forget point, fun ends => hI.2 ends.2⟩)
    _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_left (outcomeProb_mono h fun I (hI : S.EndsAt p m x (S.prim.forget z I)) => hI.1)
          (tau_nonneg (G := G) (t := t))]

end QuantumSponge.Setting
