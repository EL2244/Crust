import VrfRefine.Rotatable.Proof.Field
import VrfRefine.Rotatable.Proof.List.Cube
/-! # Reads and writes by number -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset
open Rust
open Common (Bytes)
section
variable {T : Type} [Inhabited T]
theorem vec_at (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) : v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ := by
  step*; simp [*]
theorem vec_mut (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ x b => x = v.val[i.val]! ∧ ∀ y, (b y).val = v.val.set i.val y ⦄ := by step*; simp [*]
theorem slice_at (v : Slice T) (i : Usize) (h : i.val < v.val.length) : v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ := by
  step*; simp [*]
theorem slice_mut (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ x b => x = v.val[i.val]! ∧ ∀ y, (b y).val = v.val.set i.val y ⦄ := by step*; simp [*]
theorem array_at {n : Usize} (v : Array T n) (i : Usize) (h : i.val < n.val) : v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ := by
  step*; simp [*]
theorem array_mut {n : Usize} (v : Array T n) (i : Usize) (h : i.val < n.val) :
    v.index_mut_usize i ⦃ x b => x = v.val[i.val]! ∧ ∀ y, (b y).val = v.val.set i.val y ⦄ := by step*; simp [*]
theorem set_at {l : List T} {i : ℕ} (h : i < l.length) (x : T) (j : ℕ) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with c
  · subst c; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem push_at (l : List T) (x : T) (j : ℕ) (h : j ≤ l.length) : (l ++ [x])[j]! = if j = l.length then x else l[j]! := by
  split_ifs with c
  · subst c; simp
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show j < l.length by omega)]
theorem append_at (l m : List T) (j : ℕ) : (l ++ m)[j]! = if j < l.length then l[j]! else m[j - l.length]! := by
  split_ifs with c
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left c]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (not_lt.1 c)]
theorem drop_at (l : List T) (a j : ℕ) : (l.drop a)[j]! = l[a + j]! := by simp [List.getElem!_eq_getElem?_getD]
theorem take_at (l : List T) {a j : ℕ} (h : j < a) : (l.take a)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, h]
theorem slice_at' (l : List T) {a b j : ℕ} (h : a + j < b) : (l.slice a b)[j]! = l[a + j]! := by
  rw [List.slice, take_at _ (by omega), drop_at]
theorem replicate_at {n j : ℕ} (h : j < n) (x : T) : (List.replicate n x)[j]! = x := by simp [h]
theorem map_at {U : Type} [Inhabited U] (f : T → U) {l : List T} {j : ℕ} (h : j < l.length) : (l.map f)[j]! = f l[j]! := by simp [h]
omit [Inhabited T]
theorem slice_set (v : Slice T) (i : Usize) (x : T) (h : i.val < v.val.length) : v.update i x ⦃ r => r.val = v.val.set i.val x ⦄ := by
  step*; simp [*]
theorem array_set {n : Usize} (v : Array T n) (i : Usize) (x : T) (h : i.val < n.val) :
    v.update i x ⦃ r => r.val = v.val.set i.val x ⦄ := by step*
end
theorem one_shl (k : Usize) (h : k.val < 32) : 1#usize <<< k ⦃ (z : Usize) => z.val = 2 ^ k.val ⦄ := by
  have : 2 ^ k.val < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) h
  have := usize_big
  step as ⟨z, hz⟩
  · cases System.Platform.numBits_eq <;> scalar_tac
  rw [hz, Nat.one_shiftLeft]; refine Nat.mod_eq_of_lt ?_
  have : Usize.max + 1 = Usize.size := by simp [Usize.max, Usize.size]
  omega

namespace At
attribute [scoped step] vec_at vec_mut slice_at slice_set slice_mut array_at array_set array_mut one_shl
end At
/-- Enters the body f of a loop, where e says what the range gave. -/
macro "loop_body " f:ident e:ident : tactic => `(tactic| (simp only [$f:ident, $e:ident, bind_tc_ok, lift, global_simps]; try simp only [spec_ok]))
/-- A list of words as a table. -/
def fv (l : List U128) (i : ℕ) : K := fe l[i]!
theorem fv_set {l : List U128} {i : ℕ} (h : i < l.length) (x : U128) : fv (l.set i x) = Function.update (fv l) i (fe x) := by
  funext j; rw [fv, set_at h, Function.update_apply]; split_ifs <;> rfl
theorem fv_ge {l : List U128} {i : ℕ} (h : l.length ≤ i) : fv l i = 0 := by rw [fv, getElem!_neg l i (by omega), VrfRefine.Rotatable.fe_default]
theorem fv_push (l : List U128) (x : U128) : fv (l ++ [x]) = Function.update (fv l) l.length (fe x) := by
  funext j; rw [Function.update_apply]
  by_cases c : j ≤ l.length
  · rw [fv, push_at _ _ _ c]; split_ifs <;> rfl
  · rw [if_neg (by omega), fv_ge (by simp; omega), fv_ge (by omega)]
theorem fv_drop (l : List U128) (a : ℕ) : fv (l.drop a) = from' (fv l) a := funext fun j => by rw [fv, drop_at]; rfl
theorem fv_slice (l : List U128) {a b j : ℕ} (h : a + j < b) : fv (l.slice a b) j = fv l (a + j) := by rw [fv, slice_at' _ h]; rfl
theorem fv_replicate (n : ℕ) {x : U128} (h : fe x = 0) : fv (List.replicate n x) = 0 := funext fun j => by
  by_cases c : j < n
  · rw [fv, replicate_at c, h]; rfl
  · exact fv_ge (by simpa using c)
theorem nth_fe (l : List U128) : nth fe l = fv l := funext fun i => by
  by_cases c : i < l.length
  · simp [nth, fv, c]
  · rw [fv_ge (by omega), nth, List.getD_eq_default _ _ (by simpa using c)]
end VrfRefine.Rotatable
