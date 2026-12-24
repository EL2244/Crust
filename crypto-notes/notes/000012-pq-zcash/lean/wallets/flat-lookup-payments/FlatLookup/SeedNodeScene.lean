import FlatLookup.FlatCompleteness
import FlatLookup.ByteNodeScene
/-! The node of ByteNodeScene, with its toy KEM, cipher and signatures. A deposit pays an account of kind 1, with one KEM key, made from a seed.
    The hypotheses of whole_seed hold, so the host builds a spend and the device answers. The further hypotheses inside LivesOr are not instantiated here. -/
namespace LedgerRules.Safe.SeedRestoreScene
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FL LedgerRules.Safe.Demo LedgerRules.Safe.NodeL List Fam
set_option maxRecDepth 100000
variable (o : Ops W4) (F : Fam o P0 H0)
def sdB := seedK o P0 1 (o.num 9)
def card := DefaultFormat.enrol o P0 ⟨[], kem o, 8⟩ (KL o) 2 (sdB o) (fun _ => zero o) 0
def tale : Option Sc := do
  let c := (← card o).1; let v := c.view o (sdB o)
  Sc.send o F {} ⟨[], [((X1 o).adr o P0 1 (c.avk o 2 (sdB o)) v ((X o).issue o 1 ((X o).ik o v) (o.num 5)), 30, [o.num 42, .z])], -100, 10, 60, { coin := 2 },
    (readsGap o).dig (100, [2], [], []), o.num (77 : Nat)⟩ 3
variable (s : Sc)
def pressOk : Bool := s.ch.length == 1 && (card o).any fun c => ((X1 o).credit o P0 H0 1 (c.1.avk o 2 (sdB o)) (c.1.view o (sdB o)) (kem o) (now F s.ch) s.bl []).any (·.v == 30)
def okN : Bool := (runQ o F s.acc (LbQ o) s.cl).isSome && wsOk o F s && pressOk o F s
theorem sized : (X1 oQ).X.Sized := ⟨fun _ _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
variable {s}
theorem node_gives (h : okN oQ FF s = true) (z) : ∃ c en p ys j m, card oQ = some (c, en) ∧ m.v = 30 ∧ (X1 oQ).build oQ ((FF).at' s.ch.length) ((FF).Au s.ch.length) 1 low
    ((now FF s.ch).live oQ P0 H0) (c.avk oQ 2 (sdB oQ)) (c.view oQ (sdB oQ)) ((s.ch.length - 1) / P0.E) ⟨[((0, j), m)], [], 0, 4, 26, {}, zero oQ, z⟩ = some (p, ys) ∧
    (FL.press oQ ((FF).at' s.ch.length) ⟨[], kem oQ, 8⟩ ((X1 oQ).chk oQ ((FF).at' s.ch.length) 1 ys) 2 (sdB oQ) (readsGap oQ) ys c en none false p.q none).isSome = true := by
  simp only [okN, wsOk, pressOk, Bool.and_eq_true, all_eq_true, any_eq_true, Option.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨r, tr⟩, n, ⟨c, en⟩, e, m, w, v⟩ := h
  obtain ⟨st, r⟩ := Option.isSome_iff_exists.1 r
  have an : AcceptedN _ _ _ _ _ _ _ _ s.ch _ := runQ_ok r
  have al : AllTrue FF (Ver s.acc) (UQ s.acc) := fun i e m y q => by
    obtain ⟨x, mx, ⟨⟩⟩ := mem_map.1 m; cases mem_singleton.1 q
    exact (tr x mx).1.imp fun _ v => ⟨v.1, fun y m => of_decide_eq_true (v.2 y m)⟩
  obtain ⟨g, _, _, p, ys, _, _, _, _, b, _, q, _⟩ := FL.whole_seed okF al (B := []) nofun an ⟨show P0.branch.toNat < _ by decide, show P0.dH - P0.lgE ≤ _ by decide, show P0.room < _ by decide⟩
    (Nat.le_refl 2) (fun _ _ => show P0.room ≤ wideQuad P0 false 1 by decide) ⟨rfl, show P0.C * Vs.cells P0 1 0 ≤ P0.maxN by decide, show 1 < _ by decide, Nat.two_pos, by decide⟩ (by rw [n]; decide) (F := X1 oQ)
    (lawBytes _ fun _ _ => 0) sized
    (Nat.lt_succ_self 1) ⟨show 3 + 57 * Vs.cells P0 1 0 ≤ 32768 by decide,
      Bool.and_eq_true_iff.2 ⟨decide_eq_true (show Vs.cells P0 1 0 ≤ 32 by decide), beq_self_eq_true _⟩⟩ e w (cap := 4) (chg := 26) low z (readsGap oQ) (v ▸ ⟨by decide, by decide⟩) (Nat.le_trans (Nat.sub_le ..) (by rw [n]; decide))
  exact ⟨c, en, p, ys, g.j, m, e, v, b, congrArg Option.isSome q⟩
#guard (tale oQ FF).any (okN oQ FF)
end LedgerRules.Safe.SeedRestoreScene
#print axioms LedgerRules.Safe.SeedRestoreScene.node_gives
