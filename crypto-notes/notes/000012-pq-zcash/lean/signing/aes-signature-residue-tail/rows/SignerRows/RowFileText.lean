import SignerRows.ParameterSets
import LedgerRules.CompletenessAssignment
import LedgerRules.GlueRowsToSteps
import RecursiveNode.ManySeats
/-! The row file and its text say the same (for any compression function), and what the text says in plain values. -/
namespace VerifierRows
open TowerField CompiledCircuits List RowChecker
open Leaf (BK)
/-- packed bit checks: true for all variables, as the text reads these as bits -/
def tri (l : List Nat) : List Tm := let g := (l.map (fun i => ap (.bit i) []) ++ [ap (.cst 0) [], ap (.cst 0) []]).take 3; let q := ap .fdot (g ++ g)
  (l.zip [.out 0 q, ap .xor [.out 1 q, .out 2 q], .out 1 q]).map fun x => ap .xor [ap (.bit x.1) [], x.2]
theorem tri_v (ρ) : ∀ l, ∀ z ∈ tri l, z.v ρ = 0
  | [] => nofun
  | [_] | [_, _] | _ :: _ :: _ :: _ => by
    simp only [tri, map, cons_append, nil_append, take, zip_cons_cons, zip_nil_left, zip_nil_right, forall_mem_cons, sem, Tm.v, Tm.ev, ev_ap, getD_cons_zero, getD_cons_succ, dotF, fadd, fmul, foldr, getD_nil, bitK]
    and_intros <;> first | (split_ifs <;> simp) | simp
/-- column of port j: the message words of call j / 8 + 1 -/
def col (j : Nat) : Nat := 256 * (j / 8 + 1) + 168 + j % 8
/-- a table of the file b: true blocks, all rows; it shows q at the list calls -/
def Table (c : Cf) (b : ByteArray) (cap : Nat) (q : List K) (w : Nat → K) : Prop := w 168 = 1#64 ∧ (∀ j < cap, BK (graph c) (blk w j)) ∧ (∀ r ∈ tableC b, r.Holds w) ∧ (range q.length).map (w ∘ col) = q
/-- THE TEST, both ways; all but G, b, cap is advice (u = the public word's terms) -/
def fileOk (G : Stm) (b : ByteArray) (cap : Nat) (ds : List Dv) (p : Prog) (L : Lay) (t : List (List Nat)) (u : List Tm) (p' : Prog) (a : Adv) (v : List Nat) : Bool := let T := more (tableC b) ds; let f := fun j => 256 * (cap + j) + 193
  (p.port.map (·.2) = (range G.port.length).map col && check T cap G (index T).find p L) && (same (tup G.port) (tup (v.map fun i => ap (.var i) [])) && v.zipIdx.all fun x => a.fr (f x.2) = vr (256 * x.1 + 200) && !a.isb 0 x.1) &&
  full (tableC b ++ ((range v.length).map fun j => toRow (eqR (vr (f j)) (vr (col j)))).toArray) [(⟨G.zs ++ t.flatMap tri, u, []⟩, p')] a
/-- THE table that is computed from the variables σ -/
def fill (G : Stm) (t : List (List Nat)) (u : List Tm) (p' : Prog) (a : Adv) (c : Cf) (σ : Nat → K) : Nat → K := let ρ : Env := ⟨σ, c, fun _ _ => []⟩
  wOf c (fun _ x _ _ => x) a (fun _ => ρ) (a.tm (a.parts [(⟨G.zs ++ t.flatMap tri, u, []⟩, p')]).toArray) fun j => if j = 168 then 1 else (u.getD (j - 169) .nil).v ρ
/-- both ways by named maps: variables read off a table meet the text; the table computed from variables meets the rows -/
theorem file_maps {G b cap ds p L t u p' a v} (k : fileOk G b cap ds p L t u p' a v = true) (c : Cf) (q : List K) (n : q.length = G.port.length) :
    (∀ w, Table c b cap q w → G.Met c q fun i => CompiledCircuits.ev w (L.var i)) ∧ ∀ σ, G.Met c q σ → Table c b cap q (fill G t u p' a c σ) := by
  simp only [fileOk, Bool.and_eq_true, decide_eq_true_eq, same_eq, all_eq_true, Bool.not_eq_true'] at k
  obtain ⟨⟨⟨k1, k2⟩, k3, k4⟩, k5⟩ := k; replace k3 := tup_inj k3
  refine ⟨fun w ⟨a, b, r, e⟩ => ?_, fun σ ⟨z, e⟩ => ?_⟩
  · have s := check_sat (c := c) (fun _ _ _ _ _ _ _ => id) (fun _ _ => []) a b k2 (more_holds a r)
    exact ⟨s.1, s.2.2.trans (by rw [k1, map_map, ← n, e])⟩
  let ρ : Env := ⟨σ, c, fun _ _ => []⟩
  have h0 : a.oh 0 = none := of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k5).1).2
  obtain ⟨f1, f2, f3⟩ := full_complete (c := c) (off := fun _ x _ _ => x) (E := fun _ => ρ) (px := fun j => if j = 168 then 1 else (u.getD (j - 169) .nil).v ρ) k5 (fun _ => rfl) rfl
    (forall_mem_singleton.2 ⟨forall_mem_append.2 ⟨z, forall_mem_flatMap.2 fun l _ => tri_v _ l⟩, fun i t m => by simp [show 169 + i ≠ 168 by omega, show u[i]? = _ from m]⟩) (by simp [links])
  replace f3 := f3 _ fun _ _ => rfl
  unfold fill; refine ⟨f1 168 (by omega) (by omega), fun j _ => (f2 j).1, fun r m => f3 r (Array.mem_append_left _ m), ?_⟩
  rw [← e, k3]; refine ext_getElem (by simp) fun j l _ => ?_
  simp only [length_map, length_range] at l
  have r := (holds_toRow _).1 (f3 _ (Array.mem_append_right _ (mem_toArray.2 (mem_map_of_mem (mem_range.2 l))))); have g := k4 (v[j], j) (by simp [mem_zipIdx_iff_getElem?])
  rw [CompiledCircuits.holds_eq, ev_vr, ev_vr, w_u h0 (by simp only [Adv.der, decide_eq_false_iff_not]; omega), uOf, Adv.dl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), g.1, ev_vr, w0] at r
  simp only [getElem_map, getElem_range, Function.comp]; refine r.symm.trans ?_
  simp only [show (256 * v[j] + 200) % 256 = 200 by omega, show (256 * v[j] + 200) / 256 = v[j] by omega, g.2]; rfl
attribute [local irreducible] rows in
/-- seat n of the text: the whole program holds in plain values and shows q at that seat -/
theorem seat_says {P c g n q σ} (h : ((stm P c g).seat n).Met c q σ) : ∃ r, @Says ⟨c⟩ (@rows ⟨c⟩ P g) r σ ∧ (r.drop (8 * n)).take 8 = q :=
 by
  dsimp only [stm] at h; generalize @rows ⟨c⟩ P g = m at h ⊢; exact ⟨_, @met_says ⟨c⟩ m _ σ ⟨h.1, rfl⟩, by rw [← map_drop, ← map_take]; exact h.2⟩
#print axioms file_maps
#print axioms seat_says
end VerifierRows
