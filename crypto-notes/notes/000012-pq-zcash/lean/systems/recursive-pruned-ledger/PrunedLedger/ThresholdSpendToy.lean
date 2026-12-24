import PrunedLedger.DeviceClaims
import Ledger.KernelNonVacuity
/-! A 3-of-4 account spends over two cells under each file; refused attacks; the mixed-file theft. -/
namespace PrunedLedger.M.ToyAnchors
open PrunedLedger.ToySizeRuns
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
def G : Tokens := ⟨fun η a m => mix (H .ot [η, H .tk [a]]) m, fun o m t => t == mix o m⟩
def T : Table := ⟨P, 1, [⟨0, 1, 2, 5, 6, 4, .Q, 3, 3, []⟩, ⟨4, 2, 2, 5, 6, 4, .Sp, 2, 4, []⟩,
  ⟨8, 3, 2, 5, 6, 4, .Cy, 16, 16, []⟩, ⟨9, 4, 2, 5, 6, 4, .Eo, 2, 16, []⟩]⟩
theorem T_ok : T.Ok ∧ ∀ r ∈ T.rows, 1 ≤ r.lam :=
  ⟨⟨rfl, by decide, by decide, by simp only [T, List.forall_mem_cons]; exact ⟨P_ok, P_ok, P_ok, P_ok, nofun⟩⟩, by decide⟩
def A : Roster := ⟨3, (List.range 4).map fun i => (S.pub (10 + i), H .tk [20 + i]), 5⟩
def K : Keys Nat := { keys H S 1 with avk := A.avk H }
def N : Note Nat := ⟨addr K 0, 30, 8, 9⟩
def ζ (j : Nat) : Nat := H .spr [40 + j, j, 1, 2]
/-- Hash for the plan: a co call whose last word is 8j+6 gives ζ j, the blind of cell j -/
def H2 : Hash Nat := fun t a => if t = .co ∧ a.getLastD 0 % 8 = 6 then ζ (a.getLastD 0 / 8) else H t a
def slot (i m : Nat) : Slot := ⟨S.pub (10 + i), H .tk [20 + i], sibs (H .mem) 4 (A.leaves H) i, S.sign (10 + i) m, 50 + i⟩
/-- sl j names the members in the slots of cell j; a number above 3 is an outsider -/
def pl (br : Nat) (sl : Nat → List Nat) : Plan Nat := plan P H2 K ⟨[(0, N)], [(7, 10), (8, 15), (9, 0)], addr K 1, 5, 2, 0, 0,
  [br, 0], 9, []⟩ 3 id ([0, 1].map fun j => H .cc ((sl j).map fun i => (slot i 0).ot H))
def Y (br : Nat) (sl : Nat → List Nat) : WForm := build P H (pl br sl) 0 [] 1
def ev (br : Nat) (sl : Nat → List Nat) : Ev := let Y := Y br sl
  ⟨[0, 1].map fun j => ⟨A.pol H, (Y.s j).γ, (Y.s j).rest, (Y.s j).β, 0, 2, (sl j).map (slot · (msg H (Y.eff.tx H) 0 2)),
      40 + j, 1, ζ j, 41 - j, 1, ζ (1 - j), (Y.s (1 - j)).β.headD 0, (Y.v (1 - j)).aks.tail, (Y.s (1 - j)).rest⟩,
    [0, 1].map fun j => ⟨6, (sl j).zipIdx.map fun x =>
      ((slot x.1 0).ot H, G.sign (50 + x.1) (20 + x.1) (label H (Y.eff.s H j) (Y.eff.cc j) 6 x.2))⟩⟩
def press (br : Nat) (sl : Nat → List Nat) (i m : Nat) : Press :=
  ⟨(pl br sl).run, 3, (A.pol H).root, 5, A.pairs.getD i (0, 0), m⟩
instance (x w) : Decidable (RingOnly.V P H x w) := by unfold RingOnly.V; infer_instance
abbrev Ok (br : Nat) (sl : Nat → List Nat) : Prop := Files T H S G (Y br sl).eff (ev br sl)
abbrev All (br : Nat) (sl : Nat → List Nat) : Prop := RingB T H (Y br sl) ∧ Ok br sl ∧ (press br sl 0 0).Ok T H ∧
  K.full H 0 N ∈ (Y br sl).ins
def two (a b : List Nat) : Nat → List Nat := fun j => if j = 0 then a else b
theorem pass : All 1 (fun _ => [0, 1, 3]) ∧ All 2 (two [0, 1] [3, 3]) ∧ All 3 (two [3, 0, 1] [0, 2, 1]) ∧
    All 4 (two [0, 1] [3, 7]) := by
  refine ⟨⟨⟨?_, show RingOnly.Ring P H 0 _ from ?_⟩, ?_⟩, ⟨⟨?_, show RingOnly.Ring P H 0 _ from ?_⟩, ?_⟩,
    ⟨⟨?_, show RingOnly.Ring P H 0 _ from ?_⟩, ?_⟩, ⟨?_, show RingOnly.Ring P H 0 _ from ?_⟩, ?_⟩ <;> decide +kernel
def list (br : Nat) (sl : Nat → List Nat) : List Call := (Y br sl).callsV P H ++ evCalls T H (Y br sl).eff (ev br sl) ++
  (press br sl 0 0).calls T H ++ A.calls H
theorem clean : Clean H (list 1 (fun _ => [0, 1, 3]) ++ list 2 (two [0, 1] [3, 3]) ++ list 3 (two [3, 0, 1] [0, 2, 1]) ++
    list 4 (two [0, 1] [3, 7])) := clean_of (by decide +kernel)
/-- two members, a member twice, or an outsider are refused -/
theorem refused : ¬ Ok 1 (fun _ => [0, 1, 1]) ∧ ¬ Ok 1 (fun _ => [0, 1, 7]) ∧ ¬ Ok 2 (fun _ => [0, 1]) ∧
    ¬ Ok 2 (two [0, 1] [1, 3]) ∧ ¬ Ok 2 (two [0, 3] [3, 3]) ∧ ¬ Ok 3 (fun _ => [0, 1]) ∧ ¬ Ok 3 (fun _ => [0, 1, 0]) ∧
    ¬ Ok 4 (two [0, 1] [7, 7]) ∧ ¬ Ok 4 (two [0, 1] [1, 7]) := by decide +kernel
def runs (br : Nat) (sl : Nat → List Nat) : List Press := [press br sl 0 0, press br sl 1 0, press br sl 3 1]
theorem noForg : (NoForg T H S G (runs 2 (two [0, 1] [3, 3])) (fun _ => False) A (Y 2 (two [0, 1] [3, 3])).eff
    (ev 2 (two [0, 1] [3, 3])) ∧ NoForg T H S G (runs 4 (two [0, 1] [3, 7])) (fun _ => False) A
    (Y 4 (two [0, 1] [3, 7])).eff (ev 4 (two [0, 1] [3, 7]))) ∧
    (∀ R ∈ runs 2 (two [0, 1] [3, 3]) ++ runs 4 (two [0, 1] [3, 7]), R.Ok T H) ∧ A.Safe fun _ => False := by
  refine ⟨⟨?_, ?_⟩, by decide +kernel, fun ⟨l, _, b, c⟩ => ?_⟩
  iterate 2
    rintro _ a - j m i ⟨hm, s, hs, rfl, -⟩
    replace hs := List.mem_of_getElem? hs
    revert a; revert s; revert m; decide +kernel
  cases l; exacts [absurd b (by decide), (c _ (.head _)).choose_spec.2]
end PrunedLedger.M.ToyAnchors
