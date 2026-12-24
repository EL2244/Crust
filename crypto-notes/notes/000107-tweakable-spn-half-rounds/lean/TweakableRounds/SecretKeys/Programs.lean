import TweakableRounds.Definitions

/-! # The two programs compute the two ciphers -/

noncomputable section
namespace TweakableRounds
open Cryptography QueryAlg Equiv

variable {X Tw M Q R α : Type} {w r n : ℕ}

/-- The program encrypts and decrypts with the cipher `C`, and looks up at most `lookups` entries of each S-box. -/
structure Computes (program : Program Tw M r X) (C : (Fin r → Perm X) → Tweakable Tw M) (lookups : ℕ) : Prop where
  run_eq : ∀ S query, (program query).run (access S) = access (C S) query
  costs : ∀ i query, (program query).CostsAtMost (fun lookup => if lookup.1 = i then 1 else 0) lookups

/-! ## Loops -/

private theorem run_foldlM (O : Q → R) (f : M → α → QueryAlg Q R M) (l : List α) (x : M) :
    (l.foldlM f x).run O = l.foldl (fun x a => (f x a).run O) x := by
  induction l generalizing x <;> simp [*]

/-- A loop over distinct rounds, of which only round `i` costs anything. -/
private theorem costsAtMost_foldlM [DecidableEq α] {f : M → α → QueryAlg Q R M} {cost : Q → ℕ} {c : ℕ} (i : α)
    (h : ∀ x a, (f x a).CostsAtMost cost (if a = i then c else 0)) {l : List α} (nodup : l.Nodup) (x : M) :
    (l.foldlM f x).CostsAtMost cost c := by
  suffices (l.foldlM f x).CostsAtMost cost (if i ∈ l then c else 0) from this.mono (by split_ifs <;> omega)
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at nodup
    exact ((h x a).bind (ih nodup.2)).mono (by grind)

private theorem run_queryAll (O : Q → R) (q : Fin w → Q) : (queryAll q).run O = fun a => O (q a) := by
  induction w with
  | zero => exact funext fun a => a.elim0
  | succ w ih => exact funext fun a => by cases a using Fin.cases <;> simp [queryAll, ih]

private theorem costsAtMost_queryAll {cost : Q → ℕ} {c : ℕ} {q : Fin w → Q} (h : ∀ a, cost (q a) ≤ c) :
    (queryAll (R := R) q).CostsAtMost cost (w * c) := by
  induction w with
  | zero => simp [queryAll]
  | succ w ih =>
    rw [Nat.succ_mul, add_comm _ c]
    exact (costsAtMost_query.2 (h 0)).bind fun _ => (ih fun a => h a.succ).map _

private theorem inOrder_apply (f : Fin r → Perm M) (x : M) : inOrder f x = (List.finRange r).foldl (fun x i => f i x) x := by
  rw [inOrder, List.ofFn_eq_map]
  induction List.finRange r generalizing x <;> simp [*]

private theorem inOrder_symm_apply (f : Fin r → Perm M) (y : M) :
    (inOrder f).symm y = (List.finRange r).reverse.foldl (fun y i => (f i).symm y) y := by
  rw [symm_apply_eq, inOrder_apply, List.foldl_reverse, eq_comm]
  induction List.finRange r <;> simp [*]

/-! ## The two ciphers -/

theorem networkProgram_computes (T : Fin (r + 1) → Layer Tw X w) : Computes (networkProgram T) (network T) w where
  run_eq S
    | (t, true, x) => by
      simp only [networkProgram, run_foldlM, map_eq, run_map, run_queryAll]
      exact (inOrder_apply (fun i => T i.succ t * blockwise (S i)) _).symm
    | (t, false, y) => by
      simp only [networkProgram, run_foldlM, map_eq, run_map, run_queryAll]
      exact congrArg (T 0 t).symm (.trans (by congr) (inOrder_symm_apply (fun i => T i.succ t * blockwise (S i)) y).symm)
  costs i query := by
    have round (k : Fin r) (forward : Bool) (u : Fin w → X) : (queryAll (R := X) fun a => (k, forward, u a)).CostsAtMost
        (fun lookup => if lookup.1 = i then 1 else 0) (if k = i then w else 0) := by
      refine (costsAtMost_queryAll (c := if k = i then 1 else 0) ?_).mono ?_ <;> simp
    obtain ⟨t, _ | _, x⟩ := query
    · exact (costsAtMost_foldlM i (fun _ k => round k _ _) (List.nodup_reverse.2 (List.nodup_finRange r)) x).map _
    · exact costsAtMost_foldlM i (fun _ k => (round k _ _).map _) (List.nodup_finRange r) _

/-- Adding a string is its own inverse. -/
theorem addRight_symm_str (c : Str n) : (Equiv.addRight c).symm = Equiv.addRight c := by
  rw [Equiv.addRight_symm, ZModModule.neg_eq_self]

theorem cascadeProgram_computes (h : Fin r → Tw → Str n) : Computes (cascadeProgram h) (cascade h) 1 where
  run_eq S
    | (t, true, x) =>
      (run_foldlM ..).trans (inOrder_apply (fun i => Equiv.addRight (h i t) * S i * Equiv.addRight (h i t)) x).symm
    | (t, false, y) => by
      refine (run_foldlM ..).trans (.trans ?_ (inOrder_symm_apply _ y).symm)
      simp only [Perm.mul_def, symm_trans_apply, addRight_symm_str]
      rfl
  costs i
    | (t, forward, x) => costsAtMost_foldlM i (fun _ _ => (costsAtMost_query.2 le_rfl).map _)
      (by cases forward <;> simp [List.nodup_finRange]) x

end TweakableRounds
