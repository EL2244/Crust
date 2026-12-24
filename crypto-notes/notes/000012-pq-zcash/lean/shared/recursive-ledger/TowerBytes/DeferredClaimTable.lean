import TowerBytes.NodeByteCheck
import TowerProofs.DeferredTables
import TowerProofs.FormatClaims
import TowerProofs.AgreeSound
/-! Values of deferred claims from a file's own views; a tabulated evaluation; invariance under renumbering of views. -/
namespace TowerProofs.ByteImages
open SlotProgramsModel ReferenceVerifier WeightExact
def tabO (P : Prog) (x : Nat → Nat → Q) : Q := tabP P x (inner P.view x)
def tabF (P : Prog) (x : Nat → Nat → Q) : Q := let t := (Array.range (52 * P.view.size)).map fun i => Thunk.mk fun _ => inner P.view x (i % 52) (i / 52)
  tabP P x fun p v => if p < 52 then (t[52 * v + p]?.map (·.get)).getD (inner P.view x p v) else inner P.view x p v
@[csimp] theorem tab_fast : @tabO = @tabF := by
  funext P x; unfold tabO tabF; congr 1; funext p v; split; swap; rfl
  simp only [Array.getElem?_map, Array.getElem?_range]; split; swap; rfl
  simp only [Option.map_some, Option.getD_some, Thunk.get]; congr 1 <;> omega
def va (v : List (List Q)) : Array (Array Q) := (v.map List.toArray).toArray
/-- the tabulated evaluation: gate tables below 11, programs from there on -/
def tvOf (T : Nat → Prog) (t : Nat) (v : List (List Q)) : Q := let a := va v; let x := fun i y => (a.getD i #[]).getD y 0; if t < 11 then tabN t x else tabO (T t) x
theorem va_vx (v) : (fun i y => ((va v).getD i #[]).getD y 0) = vx v := by
  funext i y; simp only [va, vx, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_toArray, List.getElem?_map]; cases v[i]? <;> simp
theorem tvOf_eq (T t v) : tvOf T t v = if t < 11 then tabN t (vx v) else tabO (T t) (vx v) := by simp only [tvOf, va_vx]
theorem tvOf_zx (T) : Zx (tvOf T) := fun t f f' a => by
  rw [tvOf_eq, tvOf_eq, show vx f = vx f' by
    funext i y; unfold vx; induction a generalizing i with
    | nil => rfl
    | cons h _ ih => cases i; exacts [h y, ih _]]
variable (VT : Array (Array Q)) (μ : Nat → Nat) (P : Prog)
def ren : Prog := { P with view := VT, form := P.form.map (List.map fun t => (t.1, μ t.2.1, t.2.2)) }
def renOk : Bool := vOk VT μ P.view && P.form.all fun l => l.all (·.2.1 < P.view.size)
theorem tab_ren (h : renOk VT μ P = true) (x) : tabO (ren VT μ P) x = tabO P x := by
  simp only [renOk, vOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Array.all_eq_true_iff_forall_mem] at h
  simp only [tabO, tabP, ren, Array.map_map]
  rw [Array.map_congr_left fun l m => ?_]
  rw [Function.comp, List.foldl_map]
  exact List.foldl_ext _ _ _ fun s t u => by simp only [SlotProgramsModel.inner, (h.1 _ (h.2 l m t u)).2]
#print axioms tab_ren
end TowerProofs.ByteImages
