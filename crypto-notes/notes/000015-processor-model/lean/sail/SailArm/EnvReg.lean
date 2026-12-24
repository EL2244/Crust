import SailArm.EnvVL
/-! # Registers and branches -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

/-! ## Registers -/

theorem gpr_cases (p : Nat → Prop) (h : ∀ n < 31, p n) (h' : ∀ n, p (n + 31)) (n) : p n :=
  if l : n < 31 then h n l else (show n - 31 + 31 = n by omega) ▸ h' (n - 31)
macro "cases31 " n:ident h:ident : tactic => `(tactic| (
  have e : $n ∈ List.range 31 := List.mem_range.2 $h
  simp only [List.range, List.range.loop, List.mem_cons, List.not_mem_nil, or_false] at e
  rcases e with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e))
theorem read_gpr_spec (h : Total σ) : read_gpr n σ = .ok (cast (gpr_type n) (get σ (gpr n))) σ := by
  refine WP.eq ?_
  induction n using gpr_cases with
  | h n l => cases31 n l <;> exact WP.read h ⟨rfl, rfl⟩
  | h' n => exact WP.read (r := R30) h ⟨rfl, rfl⟩
theorem write_gpr_spec : write_gpr n v σ = .ok () (set σ (gpr n) (cast (gpr_type n).symm v)) := by
  induction n using gpr_cases with
  | h n l => cases31 n l <;> with_unfolding_all rfl
  | h' n => with_unfolding_all rfl
theorem slice_zero (x : BitVec n) : x.extractLsb' 0 k = x.setWidth k := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi]
@[sail_simp] theorem getInt {α} [Inhabited α] (v : Vector α k) (n : Nat) : v[(n : Int)]! = v[n]! := rfl
@[sail_spec] theorem xread_spec {n : Nat} (h : Total σ) (hn : n < 32) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) : X_read n w σ = .ok ((X σ n).setWidth w) σ := by
  refine WP.eq ?_
  by_cases e : n = 31 <;> rcases hw with rfl | rfl | rfl | rfl <;> sail_run using [read_gpr_spec] <;> simp [X, e, slice_zero]
@[sail_spec] theorem xset_spec {n : Nat} {v : BitVec w} (hn : n < 32) (hw : w = 32 ∨ w = 64) : X_set n w v σ = .ok () (setX σ n (v.setWidth 64)) := by
  refine WP.eq ?_
  by_cases e : n = 31 <;> rcases hw with rfl | rfl <;> sail_run using [write_gpr_spec] <;> simp [setX, e]
@[sail_spec] theorem vread_spec {n : Nat} (h : Total σ) (hn : n < 32) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 ∨ w = 128) : V_read n w σ = .ok ((V σ n).setWidth w) σ := by
  refine WP.eq ?_
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> sail_run <;> simp [V, slice_zero]
@[sail_spec] theorem vset_spec {n : Nat} {v : BitVec w} (h : Cfg σ) (hn : n < 32) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 ∨ w = 128)
    (q : ∀ z : BitVec 2048, z.extractLsb' 0 128 = v.setWidth 128 → Q () (setZ σ n z)) : WP (V_set n w v) σ Q F := by
  unfold setZ at q
  sail_run! [h.el]
  · rename_i l hl _ _
    refine q _ ?_
    rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp only [sail_simp, seval] <;> ext i hi <;>
      simp [← BitVec.getLsbD_eq_getElem, getLsbD_update, hi, show i < 2048 by omega, show i < 1024 by omega, show i < 512 by omega, show i < 256 by omega]
  · exact q _ (slice_update_same _ _ (by omega))

/-! ## Branches -/

theorem low56 (t : W) (ht : t.toNat < 2 ^ 55) : t.extractLsb' 55 1 = 0#1 ∧ (t.extractLsb' 0 56).setWidth 64 = t := by
  constructor <;> apply BitVec.eq_of_toNat_eq <;> simp [Nat.shiftRight_eq_div_pow] <;> omega
@[sail_spec] theorem branchAddr_spec (h : Cfg σ) (ht : t.toNat < 2 ^ 55) : AArch64_BranchAddr t 0#2 σ = .ok t σ := WP.eq (by
  cases e : inHost σ <;> sail_run! [e, low56 t ht] <;> sail_rfl)
@[sail_spec] theorem imp_eret (h : Total σ) (q : ∀ b, Q b σ) : WP (__IMPDEF_boolean "SPE prev br on eret") σ Q F := by sail_run <;> apply q
@[sail_spec] theorem imp_isb (h : Total σ) (q : ∀ b, Q b σ) : WP (__IMPDEF_boolean "SPE prev br on isb") σ Q F := by sail_run <;> apply q
@[sail_spec] theorem imp_exception (h : Total σ) (q : ∀ b, Q b σ) : WP (__IMPDEF_boolean "SPE prev br on exception") σ Q F := by sail_run <;> apply q
@[sail_spec] theorem notTaken_spec (h : Cfg σ) : BranchNotTaken ty c σ = .ok () σ := WP.eq (by sail_run! <;> sail_rfl)
@[sail_spec] theorem brbe_spec (h : Cfg σ) : BRBEBranch ty c t σ = .ok () (set σ __last_branch_valid false) := WP.eq (by
  sail_run! [h.el, h.brbe1, h.brbe2] <;> sail_rfl)
@[sail_spec] theorem speBranch_spec {t : W} (h : Cfg σ) : SPEBranch t ty c true σ = .ok () (set σ SPESamplePreviousBranchAddressValid false) := WP.eq (by
  cases ty <;> sail_run! <;> sail_rfl)

/-- The state after a taken branch; a, b: two flags of Sail's bookkeeping -/
def jump (σ : St) (ty : BranchType) (t : W) (a b : Bool) : St :=
  set (set (set (set (set σ Branchtypetaken ty) __last_branch_valid a) SPESamplePreviousBranchAddressValid b) _PC t) __BranchTaken true
theorem set_comm (σ : St) {r r'} (v v') (h : r ≠ r') : set (set σ r v) r' v' = set (set σ r' v') r v := by
  simp only [set]; congr 1; ext x y; simp only [Std.ExtDHashMap.get?_insert]
  by_cases a : r = x <;> by_cases b : r' = x <;> simp_all
@[sail_spec] theorem branchTo_spec {t : BitVec 64} (h : Cfg σ) (ht : t.toNat < 2 ^ 55) (hty : (ty == .BranchType_RESET) = false)
    (q : ∀ a b, Q () (jump σ ty t a b)) : WP (BranchTo t ty c) σ Q F := by
  have t0 := h.toTotal
  have e1 : set (set σ Branchtypetaken ty) __last_branch_valid (get σ __last_branch_valid) = set σ Branchtypetaken ty := by
    rw [← get_set_ne σ ty (r := Branchtypetaken) (by decide), set_get (t0.set _ _)]
  have e2 (a) : set (set (set σ Branchtypetaken ty) __last_branch_valid a) SPESamplePreviousBranchAddressValid (get σ SPESamplePreviousBranchAddressValid) =
      set (set σ Branchtypetaken ty) __last_branch_valid a := by
    rw [← get_set_ne σ ty (r := Branchtypetaken) (by decide), ← get_set_ne _ a (r := __last_branch_valid) (by decide), set_get ((t0.set _ _).set _ _)]
  cases ty <;> first | (exact absurd hty (by decide)) | sail_run! [h.el]
  all_goals first
    | exact q _ _
    | (have := q false (get σ SPESamplePreviousBranchAddressValid); unfold jump at this; rwa [e2] at this)
    | (have := q (get σ __last_branch_valid) false; unfold jump at this; rwa [e1] at this)
    | (have := q (get σ __last_branch_valid) (get σ SPESamplePreviousBranchAddressValid); unfold jump at this; rwa [e2, e1] at this)

end SailArm
