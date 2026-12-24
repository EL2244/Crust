import TowerBytes.NodeByteCheck
import TowerProofs.BatchMergeComplete
/-! What the native checker admits can be wrapped, merged, or taken as a base batch: the parent's relation has a client, for any pads. -/
namespace TowerProofs.ByteImages
open SlotProgramsModel SlotProgramsModel.ChainGlue
open Rows (E)
variable {P : Prog} {tv : ℕ → List (List Q) → Q} {x : ℕ → Q} {u : UK} {c : Kid} {fd : Q × Q} {σ ρ : Type} {A : Adv σ} {s : σ} {tm : ℕ → ℕ} {l : List (Ins Fm × Fm × ℕ)} {sf : List Fm}
  {R : Raw} {μ inv ix : ℕ → ℕ} {C : Tb → Adv ρ × ρ}
variable (P tv x tm sf) in
def Wit (r : List Q) : Prop := ∀ g : ℕ → Q, ∃ W, P.Rows tv x W ∧ P.rdS sf (wd W x) = r ∧ ∀ p, p % 4096 < 52 → tm p = 0 → wd W x p = g p
variable (o : okN R P.view μ inv ix C c.ns (last c fd) = true) (np : noPub c.body = true)
include o np
theorem has_node {S b r} (n : S.length = c.ns) (h : (nodeCheck R tv S b).Runs (fun g => g.2 = E g.1) true) : Has E ⟨P.view, tv, x⟩ r c fd S :=
  have ⟨_, _, _, h⟩ := node_run (n := last c fd) (fun f hf X => by rw [last, last, ← hf fd.1, ← hf fd.2]; exact child_sim hf c (_, _) [] X fun _ => .ret []) (n ▸ o) h; has_of np h
/-- an admitted node, public words = the digest of its statement -/
theorem wrap_live {S b bv} (wf : P.wf = true) (k : Full.full P.tb tm A s ((Top.m c).pg bv) l sf = true) (e : c.fds = [fd]) (n : S.length = c.ns) (h : (nodeCheck R tv S b).Runs (fun g => g.2 = E g.1) true)
    (z : ∀ d, Dig (fun g => g.2 = E g.1) c.rank S d → d = [x 1, x 2]) : Wit P tv x tm sf [] :=
  have ⟨_, _, _, h⟩ := node_run (n := last c fd) (fun f hf X => by rw [last, last, ← hf fd.1, ← hf fd.2]; exact child_sim hf c (_, _) [] X fun _ => .ret []) (n ▸ o) h
  wit wf k (fun _ hf => top_pg_sim hf bv _) (txtW_can (ϖ := ⟨P.view, tv, x⟩) np e n h z)
variable (wf : P.wf = true) (ha : okA u P.view = true) (sd : u.spd < 16)
include wf ha sd
/-- two admitted nodes on ordered lists C, D; any ordered sublist T of the union -/
theorem merge_live {α β} [LinearOrder β] {κ : α → β} (w : α → Q × Q) {e : Q} {n rt hr sp a b p q} {C D T : List α} (k : Full.full P.tb tm A s (txtM u n c fd) l sf = true) (n2 : c.ns = 2)
    (ln : C.length + D.length ≤ n) (sC : Fall κ C) (sD : Fall κ D) (sT : Fall κ T) (m : ∀ x ∈ T, x ∈ C ∨ x ∈ D)
    (le : BitVec.toNat e < 2 ^ 64) (na : NearF E u (anc E u e rt hr sp) sp a) (nb : NearF E u (anc E u e rt hr sp) sp b) :
    let y := hI E u (ch E u (C.map w)) a; let y' := hI E u (ch E u (D.map w)) b
    (nodeCheck R tv [y.1, y.2] p).Runs (fun g => g.2 = E g.1) true → (nodeCheck R tv [y'.1, y'.2] q).Runs (fun g => g.2 = E g.1) true →
    hI E u (ch E u (T.reverse.map w)) (anc E u e rt hr sp) = (x 1, x 2) → Wit P tv x tm sf [y.1, y.2, y'.1, y'.2] := fun i j z =>
  wit wf k (fun _ hf => txtM_sim hf u n c fd) (txtM_can (ϖ := ⟨P.view, tv, x⟩) ha sd w ln sC sD sT m le na nb (has_node o np n2.symm i) (has_node o np n2.symm j) z)
/-- an admitted batch on S; any set t of slots that open -/
theorem base_live {e : Q} {rt hr sp m S p} {D a : ℕ → Q × Q} {t : ℕ → Bool} (k : Full.full P.tb tm A s (txtB u true c fd) l sf = true) (ls : S.length = c.ns) (n : c.ns / 4 = 128 * m) (le : BitVec.toNat e < 2 ^ 64)
    (v : ∀ j, NearF E u (anc E u e rt hr sp) sp (a j)) (q : ∀ j < 128 * m, t j → hI E u (D j) (a j) = SlotProgramsModel.pr S (2 * j)) (i : (nodeCheck R tv S p).Runs (fun g => g.2 = E g.1) true)
    (z : hI E u (ch E u (((List.range (128 * m)).filter t).map fun j => hI E u (D j) (SlotProgramsModel.pr S (2 * j + 1))).reverse) (anc E u e rt hr sp) = (x 1, x 2)) : Wit P tv x tm sf S :=
  wit wf k (fun _ hf => txtB_sim hf u true c fd) (txtB_can (ϖ := ⟨P.view, tv, x⟩) ha sd ls n le v q (has_node o np ls i) z)
#print axioms wrap_live
#print axioms merge_live
#print axioms base_live
end TowerProofs.ByteImages
