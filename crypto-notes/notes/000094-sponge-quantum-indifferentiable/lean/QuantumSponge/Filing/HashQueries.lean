import QuantumSponge.Filing.Calls
import Shared.Quantum.Permutation.Soundness

/-! # Γ matches the hash queries (Lemma 9.8)

With all its registers decompressed, the ideal world gives every path a state. Along the path of a query, these states agree
with those of the real world, up to an error of 4√τ for each block. -/

noncomputable section
namespace QuantumSponge.Setting
open Matrix Finset Shared.Quantum
open scoped Kronecker
variable {Φ Z M Ω X G : Type} (S : Setting Φ Z M Ω X G) [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
  [Nonempty X] [Fintype G] [DecidableEq G] [Inhabited G] [Fintype M] [Fintype Φ] [DecidableEq Φ]

def openAll : Op S.Ideal := 1 ⊗ₖ (tensorPi (fun _ : S.paths => compression G) ⊗ₖ 1)

/-- The state of `p` in the decompressed ideal world. -/
def idealState (k : S.Ideal) (p : List M) : X := S.stateAt p (S.extend S.iv k.1 p) ((S.extend none k.2.1 p).getD default)

/-- Keeps only the states of the prefixes of `p`. -/
def along (p : List M) (F : List M → X) (p' : List M) : X := if p' <+: p then F p' else S.iv

/-- The states along `p` in the real world. -/
def trace (p : List M) (φ : Φ) : List M → X := S.along p (S.walk (S.prim.eval φ))

variable {S} {p : List M} {m : M} {n t : ℕ} {F F' : List M → X}

theorem isReflection_openAll : IsReflection S.openAll :=
  isReflection_one.kronecker (IsReflection.kronecker ⟨by simp [conjTranspose_tensorPi], by simp [tensorPi_mul]⟩ isReflection_one)

theorem along_eq_iff : S.along p F = S.along p F' ↔ ∀ p', p' <+: p → F p' = F' p' :=
  funext_iff.trans (forall_congr' fun p' => by by_cases h : p' <+: p <;> simp [along, h])

theorem along_snoc_eq_iff : S.along (p ++ [m]) F = S.along (p ++ [m]) F' ↔ F (p ++ [m]) = F' (p ++ [m]) ∧ S.along p F = S.along p F' := by
  simp only [along_eq_iff, List.prefix_concat_iff, forall_eq_or_imp]

theorem trace_self (φ : Φ) : S.trace p φ p = S.walk (S.prim.eval φ) p := ite_eq_left List.prefix_rfl

theorem walk_snoc (φ : Φ) : S.walk (S.prim.eval φ) (p ++ [m]) = S.prim.eval φ (S.input (S.trace p φ p) m) := by
  simp [trace_self, Iteration.walk]

theorem trace_snoc (φ : Φ) :
    S.trace (p ++ [m]) φ = Function.update (S.trace p φ) (p ++ [m]) (S.prim.eval φ (S.input (S.trace p φ p) m)) := by
  funext p'
  by_cases e : p' = p ++ [m]
  · rw [e, Function.update_self, trace_self, walk_snoc]
  · simp [trace, along, List.prefix_concat_iff, e]

theorem along_trace (φ : Φ) : S.along p (S.trace (p ++ [m]) φ) = S.trace p φ :=
  along_eq_iff.2 fun _ h => ite_eq_left (h.trans (List.prefix_append _ _))

/-- A state that depends on the states along `p` has at most `|p|` more degrees. -/
theorem trace_mem_degreeLE {χ : (List M → X) → Ket Φ} (hχ : ∀ F, χ F ∈ S.prim.degreeLE t) :
    (fun φ => χ (S.trace p φ) φ) ∈ S.prim.degreeLE (t + p.length) := by
  induction p using List.reverseRecOn generalizing t χ with
  | nil =>
    have start (φ) : S.trace [] φ = S.along [] fun _ => S.iv := along_eq_iff.2 fun _ h => by rw [List.prefix_nil.1 h]; rfl
    simp only [start]
    exact hχ _
  | append_singleton p m ih =>
    simp only [trace_snoc]
    rw [List.length_append, add_comm p.length, ← add_assoc]
    exact ih (χ := fun F φ => χ (Function.update F (p ++ [m]) (S.prim.eval φ (S.input (F p) m))) φ) fun F =>
      splice_mem_degreeLE _ (χ := fun a => χ (Function.update F (p ++ [m]) a)) fun _ => hχ _

/-- The states along `p` determine `|p|` entries of the primitive. -/
theorem exists_entries (hp : p = [] ∨ p ∈ S.paths) (φ₀ : Φ) :
    ∃ K, #K ≤ p.length ∧ S.Reaches K p (S.trace p φ₀ p) ∧ ∀ φ, S.trace p φ = S.trace p φ₀ → S.prim.Contains φ K := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨∅, le_rfl, trace_self (S := S) (p := []) φ₀ ▸ .nil, fun _ _ => IdealOracle.contains_empty⟩
  | append_singleton p m ih =>
    replace hp := hp.resolve_left (by simp)
    obtain ⟨K, size, reaches, known⟩ := ih (S.parent_mem hp)
    refine ⟨insert (S.input (S.trace p φ₀ p) m, S.trace (p ++ [m]) φ₀ (p ++ [m])) K, (card_insert_le _ _).trans (by simpa using size),
      .snoc (reaches.mono (subset_insert _ _)) hp (mem_insert_self _ _), fun φ same => ?_⟩
    have before : S.trace p φ = S.trace p φ₀ := (along_snoc_eq_iff.1 same).2
    refine IdealOracle.contains_insert.2 ⟨?_, known φ before⟩
    rw [← S.prim.entry_forward (S.prim.point_forward _), S.prim.has_entry, ← same, ← before, trace_self (p := p ++ [m]), walk_snoc]
    rfl

variable (e : S.prim.Embedding) (close : e.Close n (2 / √(Fintype.card X))) (small : SmallLoad X G n)
include close small

/-- One block: if the primitive is known to lead along `p` to `s`, then after Γ the next path has the right state. -/
theorem one_block {K : Finset (Ω × X)} {s : X} (hs : S.Reaches K p s) (hq : p ++ [m] ∈ S.paths) (hK : #K ≤ n) :
    ∃ Λ : Matrix S.Ideal Φ ℂ, (∀ k φ, (S.openAll * Λ) k φ ≠ 0 → S.idealState k (p ++ [m]) = S.prim.eval φ (S.input s m)) ∧
      ∀ ψ ∈ S.prim.degreeLE n, (∀ φ, ψ φ ≠ 0 → S.prim.Contains φ K) → ‖(S.Γ e - Λ) *ᵥ ψ‖₂ ≤ 2 * √(tau G n) * ‖ψ‖₂ := by
  have point := S.prim.point_forward (S.input s m)
  unfold Primitive.eval
  generalize S.prim.forward (S.input s m) = z at point ⊢
  let Ready (I) := S.Reaches (S.prim.forget z I) p s
  let Answered (I) := (S.Good I ∧ Ready I) ∧ S.prim.Defined z I
  have extends_ {I} (good : S.Good I) (ready : Ready I) : S.Extends p m (S.input s m) I :=
    ⟨good, hq, s, ready.mono (S.prim.forget_subset z I), rfl⟩
  refine ⟨S.write (p ++ [m]) * basisMap S.file * proj Answered * e.Wz z, fun k φ ne => ?_, fun ψ hψ known => ?_⟩
  · change (S.openAll *ᵥ (S.write (p ++ [m]) * basisMap S.file * proj Answered) *ᵥ fun I => e.Wz z I φ) k ≠ 0 at ne
    rw [← mulVec_mulVec, proj_eq_mask, mulVec_mulVec, mul_basisMap] at ne
    obtain ⟨I, written, hI⟩ := exists_ne_zero_of_mulVec_ne_zero ne
    obtain ⟨⟨⟨good, ready⟩, -⟩, hI⟩ := mask_ne_zero.1 hI
    change (S.openAll *ᵥ fun k => S.write (p ++ [m]) k (S.file I)) k ≠ 0 at written
    rw [openAll, one_kronecker_mulVec, kronecker_one_mulVec] at written
    simp only [idealState, extend, dite_eq_left hq]
    exact stateAt_of_write (q := ⟨_, hq⟩) _ rfl ((file_eq_some good.isDatabase).2 ((extends_ good ready).reaches.2
      (S.prim.entry_forward point _ ▸ e.read z I φ hI))) written
  have length := e.isIsometry.norm₂_mulVec ψ
  have short := (norm_mask_le Ready (e.W *ᵥ ψ)).trans_eq length
  have missing := close.missing_le_of_permutation (S.manyAnswers n) Fintype.card_pos (by have := small.size; have := small.rate; omega) hψ
    (fun k _ => ⟨_, k.2, (S.prim.entry_forward (S.prim.point_forward k.1) k.2).symm⟩) known
  have valid := (e.valid z ψ).proj (S.Reaches · p s)
  have commute := compressAlong_proj_mulVec (S.prim.forget_forget z) (S.Reaches · p s) (e.W *ᵥ ψ)
  simp only [proj_eq_mask] at missing valid commute
  -- The entries that lead to `s` are in the database.
  have present : ‖S.write [] *ᵥ rewrite S.Good S.file (e.W *ᵥ ψ) - S.write [] *ᵥ rewrite S.Good S.file (mask Ready (e.W *ᵥ ψ))‖₂ ≤
      7 / 2 * (√(tau G n) / 16) * ‖ψ‖₂ := by
    have only : rewrite S.Good S.file (e.W *ᵥ ψ - mask Ready (e.W *ᵥ ψ)) =
        rewrite (fun I => S.Good I ∧ ¬Ready I) S.file (mask (¬K ⊆ ·) (e.W *ᵥ ψ)) := by
      rw [← eq_sub_of_add_eq' (mask_add_not Ready _), rewrite, rewrite, mask_mask, mask_mask]
      exact congrArg _ (mask_congr fun I _ => (and_iff_left_of_imp fun h sub =>
        h.2 (Extends.reaches_forget point ⟨h.1, hq, s, hs.mono sub, rfl⟩ (hs.mono sub) le_rfl)).symm)
    rw [← mulVec_sub, ← rewrite_sub, only]
    refine (norm_write_file_le (fun _ h => ⟨h.1, _, .nil⟩) _).trans (missing.trans ?_)
    gcongr
    exact small.sqrt_div_le (by exact_mod_cast hK.trans (Nat.le_add_right n 4))
  -- The projection at `p` can be omitted.
  have omitted : ‖S.write [] *ᵥ rewrite S.Good S.file (mask Ready (e.W *ᵥ ψ)) -
      S.write p *ᵥ rewrite S.Good S.file (mask Ready (e.W *ᵥ ψ))‖₂ ≤ √(tau G n) / 16 * ‖ψ‖₂ := by
    refine (norm_write_sub_le (s := s) fun x hx => ?_).trans (mul_le_mul (small.sqrt_div_le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      ((norm_file_le (fun _ => id) _).trans ((norm_mask_le _ _).trans short)) (norm₂_nonneg _) (by positivity))
    obtain ⟨I, good, hI, rfl⟩ := exists_of_rewrite_ne_zero hx
    exact ⟨prefixClosed_file good.isDatabase,
      (stateOf_file good.isDatabase).2 (Reaches.mono (mask_ne_zero.1 hI).1 (S.prim.forget_subset z I))⟩
  -- The tree is extended.
  have extended : ‖S.write p *ᵥ rewrite S.Good S.file (mask Ready (e.W *ᵥ ψ)) -
      S.write (p ++ [m]) *ᵥ rewrite Answered S.file (S.prim.compress z *ᵥ e.W *ᵥ ψ)‖₂ ≤ 1.64 * √(tau G n) * ‖ψ‖₂ := by
    have estimate := extend_error (p := p) (m := m) small point valid fun I hI => e.size n ψ hψ I (mask_ne_zero.1 hI).2
    have same {I} : S.Extends p m (S.input s m) I ∧ Ready I ↔ S.Good I ∧ Ready I :=
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨extends_ h.1 h.2, h.2⟩⟩
    have before : mask (S.Extends p m (S.input s m)) (mask Ready (e.W *ᵥ ψ)) = mask S.Good (mask Ready (e.W *ᵥ ψ)) := by
      simp only [mask_mask, same]
    have after : mask (S.Extends p m (S.input s m)) (S.prim.compress z *ᵥ mask Ready (e.W *ᵥ ψ)) =
        mask Answered (S.prim.compress z *ᵥ e.W *ᵥ ψ) :=
      (congrArg _ commute).trans <| (mask_mask _ _ _).trans <| mask_congr fun I hI => same.trans <| .symm <| and_iff_left_of_imp fun h =>
        by_contra fun new => hI (IdealOracle.compress_mulVec_of_not_defined (e.valid z ψ) h.1.isDatabase new)
    rw [norm_le_iff_normSq_le (by positivity), mul_pow, Real.sq_sqrt tau_nonneg, rewrite, rewrite, ← before, ← after]
    exact estimate.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) tau_nonneg)
      ((outcomeProb_le_normSq _ _).trans (norm₂_le_norm₂.1 short)) (outcomeProb_nonneg _ _) (mul_nonneg (sq_nonneg _) tau_nonneg))
  have embedding := (norm_write_file_le (Kept := Answered) (o := p ++ [m]) (fun I h => ⟨h.1.1, (has_file h.1.1.isDatabase).1
    (((extends_ h.1.1 h.1.2).has point).2 h.2)⟩) _).trans
      ((close z ψ hψ).trans (mul_le_mul_of_nonneg_right small.two_div_sqrt_le (norm₂_nonneg _)))
  rw [rewrite_sub, mulVec_sub] at embedding
  rw [sub_mulVec, Γ_mulVec]
  simp only [← mulVec_mulVec, proj_eq_mask]
  refine ((norm₂_triangle _ _ _).trans (add_le_add present ((norm₂_triangle _ _ _).trans (add_le_add omitted
    ((norm₂_triangle _ _ _).trans (add_le_add extended embedding)))))).trans ?_
  linarith [mul_nonneg (Real.sqrt_nonneg (tau G n)) (norm₂_nonneg ψ)]

/-- The part of Γψ in which the two worlds disagree somewhere along `p` is small. -/
theorem path_error (hp : p = [] ∨ p ∈ S.paths) (short : p.length ≤ n) {ψ : Ket Φ}
    (hψ : ∀ E : (List M → X) → Prop, mask (fun φ => E (S.trace p φ)) ψ ∈ S.prim.degreeLE n) :
    ‖(S.openAll * S.Γ e - pinch (fun k => S.along p (S.idealState k)) (S.trace p) (S.openAll * S.Γ e)) *ᵥ ψ‖₂ ≤
      4 * p.length * √(tau G n) * ‖ψ‖₂ := by
  induction p using List.reverseRecOn with
  | nil =>
    rw [pinch_eq_self (key' := S.trace []) fun _ _ _ => along_eq_iff.2 fun _ h => by
      simp [List.prefix_nil.1 h, idealState, Iteration.stateAt, Iteration.walk]]
    simp
  | append_singleton p m ih =>
    replace hp := hp.resolve_left (by simp)
    rw [List.length_append, List.length_singleton] at short ⊢
    have degree (E : (List M → X) → X → Prop) : mask (fun φ => E (S.trace p φ) (S.walk (S.prim.eval φ) (p ++ [m]))) ψ ∈
        S.prim.degreeLE n := by
      simpa only [along_trace, trace_self] using hψ fun F => E (S.along p F) (F (p ++ [m]))
    have earlier := ih (S.parent_mem hp) (by omega) fun E => degree fun F _ => E F
    have last := norm_pinch_le (key := fun k => S.along p (S.idealState k)) (key' := S.trace p) (ψ := ψ) (ε := 2 * (2 * √(tau G n)))
      (Γ := S.openAll * S.Γ e - pinch (S.idealState · (p ++ [m])) (fun φ => S.walk (S.prim.eval φ) (p ++ [m])) (S.openAll * S.Γ e))
      (by positivity) fun F => by
        by_cases occurs : ∃ φ₀, S.trace p φ₀ = F
        swap
        · rw [mask_eq_zero fun φ _ h => occurs ⟨φ, h⟩]; simp
        obtain ⟨φ₀, rfl⟩ := occurs
        obtain ⟨K, size, reaches, known⟩ := exists_entries (S.parent_mem hp) φ₀
        obtain ⟨Λ, certain, near⟩ := one_block e close small reaches hp (by omega)
        have near' {χ} (hχ : χ ∈ S.prim.degreeLE n) (on : ∀ φ, χ φ ≠ 0 → S.trace p φ = S.trace p φ₀) :
            ‖(S.openAll * S.Γ e - S.openAll * Λ * proj (S.trace p · = S.trace p φ₀)) *ᵥ χ‖₂ ≤ 2 * √(tau G n) * ‖χ‖₂ := by
          rw [sub_mulVec, ← mulVec_mulVec _ (S.openAll * Λ), proj_eq_mask, mask_eq_self on, ← sub_mulVec, ← Matrix.mul_sub, ← mulVec_mulVec,
            isReflection_openAll.isUnitary.norm₂_mulVec]
          exact near χ hχ fun φ h => known φ (on φ h)
        refine norm_sub_pinch_le (by positivity) (fun k φ ne => ?_)
          (near' (degree fun F _ => F = S.trace p φ₀) fun _ h => (mask_ne_zero.1 h).1)
          fun w => near' ?_ fun _ h => (mask_ne_zero.1 (mask_ne_zero.1 h).2).1
        · rw [proj, mul_diagonal] at ne
          rw [walk_snoc, (by_contra fun no => right_ne_zero_of_mul ne (ite_eq_right no) : S.trace p φ = S.trace p φ₀)]
          exact certain k φ (left_ne_zero_of_mul ne)
        · rw [mask_mask]; exact degree fun F a => a = w ∧ F = S.trace p φ₀
    refine le_trans (le_of_eq ?_) ((norm₂_add_le _ _).trans ((add_le_add earlier last).trans_eq (by push_cast; ring)))
    rw [← add_mulVec]
    refine congrArg (fun A : Matrix S.Ideal Φ ℂ => ‖A *ᵥ ψ‖₂) (Matrix.ext fun k φ => ?_)
    by_cases before : S.along p (S.idealState k) = S.along p (S.walk (S.prim.eval φ)) <;>
      by_cases now : S.idealState k (p ++ [m]) = S.walk (S.prim.eval φ) (p ++ [m]) <;> simp [pinch, trace, along_snoc_eq_iff, before, now]

omit close small in
theorem ReadsPath.exists_path {B : Type} {ℓ : ℕ} {γ : (List M → X) → B} (reads : S.ReadsPath ℓ γ) :
    ∃ p, p.length ≤ ℓ ∧ (p = [] ∨ p ∈ S.paths) ∧ (∀ φ, γ (S.walk (S.prim.eval φ)) = γ (S.trace p φ)) ∧
      ∀ k, γ (S.extend S.iv k.1) = γ (S.along p (S.idealState k)) := by
  obtain ⟨p, short, hp, only⟩ := reads
  refine ⟨p, short, hp, fun φ => only _ _ fun p' h => ?_, fun k => only _ _ fun p' h => ?_⟩
  · rw [trace, along, ite_eq_left h]
  · funext g
    rw [along, ite_eq_left h]
    unfold idealState Iteration.stateAt
    split_ifs <;> simp only [S.setInner_setInner]

omit close small in
theorem ReadsPath.raises_degree {B : Type} {ℓ : ℕ} {γ : (List M → X) → B} (reads : S.ReadsPath ℓ γ) :
    (Reading.plain fun φ => γ (S.walk (S.prim.eval φ))).Raises S.prim.degreeLE ℓ := fun t χ hχ => by
  obtain ⟨p, short, -, real, -⟩ := reads.exists_path
  simp only [Reading.plain_select, real]
  exact IdealOracle.degreeLE_mono (by omega) (trace_mem_degreeLE (p := p) fun F => hχ (γ F))

/-- **Lemma 9.8.** After Γ, a hash query of `ℓ` blocks returns what it returns in the real world, up to an error of 4ℓ√τ. -/
theorem ReadsPath.tracks {B : Type} {ℓ : ℕ} {γ : (List M → X) → B} (reads : S.ReadsPath ℓ γ) (ht : t + ℓ ≤ n) :
    (Reading.plain fun k : S.Ideal => γ (S.extend S.iv k.1)).Tracks (S.Γ e) (fun φ => γ (S.walk (S.prim.eval φ))) (S.prim.degreeLE t)
      (4 * ℓ * √(tau G n)) := by
  classical
  obtain ⟨p, short, hp, real, ideal⟩ := reads.exists_path
  refine ⟨S.openAll * pinch (fun k => S.along p (S.idealState k)) (S.trace p) (S.openAll * S.Γ e), fun k φ ne => ?_, fun χ hχ => ?_⟩
  · rw [Reading.plain, Matrix.one_mul] at ne
    obtain ⟨k', -, term⟩ := exists_ne_zero_of_sum_ne_zero ne
    have same : k.1 = k'.1 := by_contra fun no => left_ne_zero_of_mul (left_ne_zero_of_mul term) (one_apply_ne no)
    show γ (S.extend S.iv k.1) = γ _
    rw [same, ideal, real, (pinch_ne_zero.1 (right_ne_zero_of_mul term)).1]
  · rw [← isReflection_openAll.isUnitary.norm₂_mulVec, mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc S.openAll S.openAll,
      isReflection_openAll.mul_self, Matrix.one_mul]
    refine (path_error e close small hp (by omega) fun E => ?_).trans (by gcongr)
    convert IdealOracle.degreeLE_mono (show t + p.length ≤ n by omega)
      (trace_mem_degreeLE (S := S) (χ := fun F => if E F then χ (γ F) else 0) fun F => by split_ifs; exacts [hχ _, zero_mem _]) using 1
    funext φ
    by_cases h : E (S.trace p φ) <;> simp [mask, h, real]

end QuantumSponge.Setting
