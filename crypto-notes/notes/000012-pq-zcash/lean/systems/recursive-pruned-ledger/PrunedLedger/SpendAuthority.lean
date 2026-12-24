import PrunedLedger.HonestLocality
import PrunedLedger.ThresholdSpendToy
/-! Authority. H is any function. -/
namespace PrunedLedger.LedgerResults
open M
variable {P : Params} {T : Table} (H : Hash Nat) (S : Scheme Nat) (G : Tokens)
/-- N1 is not needed; Eo is taken for any lam. -/
theorem quorum_has_backers (f lam x) (e : Ev) (A : Roster) (j) : Clean H (e.calls H f lam x ++ A.calls H) → 1 ≤ lam →
    Pass P H S G f lam x e → j < x.c → (e.a j).avk H = A.avk H →
    A.Has (max 1 A.thr) fun _ k => ∃ m i, BacksAt H S G f x e k j m i := fun c hl p hj a =>
  let ⟨_, i, g⟩ := transfer c
  have l := Ev.loc (P := P) (S := S) (G := G) (ag_append.1 g).1
  let ⟨u, nd, ln, q⟩ := quorum_backs i hl (l.pass p) hj (R := A) (by rw [l.avk j hj, Roster.loc (ag_append.1 g).2, a])
  ⟨u, nd, ln, fun π m => let ⟨k, b, m, i, d⟩ := q π m; ⟨k, b, m, i, l.backs _ _ _ _ d⟩⟩
/-- under Sp one wide cell makes every cell wide, with the same policy and a γ of the range (0, c) -/
theorem quorum_wide_range (lam x) (e : Ev) (j) : Clean H (e.calls H .Sp lam x) → 1 ≤ lam → Pass P H S G .Sp lam x e → j < x.c →
    lam < (e.a j).pol.thr → (e.a j).pol.thr ≤ lam * x.c ∧ ∀ m < x.c, (e.a m).pol = (e.a j).pol ∧
      (e.a m).γ = H .rng [H .spr [(e.a m).z, m, (e.a m).bd, lam], 0, x.c] := fun c hl p hj w => by
  obtain ⟨_, i, g⟩ := transfer c
  have q := (Ev.loc g).pass p
  obtain ⟨a, b, d⟩ := (q.seats i hl hj).2 (.inl rfl) w
  refine ⟨d, fun m hm => ?_⟩
  obtain ⟨k1, k2, k3⟩ := q.kin i hl hj w m hm
  have := ((p m hm).2.2.2.resolve_left fun n => by have := n.1; rw [k1] at this; omega).2.1.1
  exact ⟨k1, by rw [this, Au.Γ, k2, k3, a, b]⟩
/-- the property holds at (thr, ∅) and is kept by slots and by growth of set -/
theorem quorum_slot_invariant (root m thr) : let I := fun need (set : List Nat) => ∃ l : List Slot, l.length + need = thr ∧
      (∀ s ∈ l, s.Signed H S root m ∧ s.place ∈ set) ∧ (l.map (·.place)).Nodup
    I thr [] ∧ ∀ n t l n' t' t2, I n t → Adds H S root m l n t n' t' → t' ⊆ t2 → I n' t2 := by
  refine ⟨⟨[], by simp⟩, fun n t l n' t' t2 ⟨k, a, b, c⟩ h s => ?_⟩
  obtain ⟨h1, h2, h3, rfl⟩ := h.spec
  refine ⟨k ++ l, by simp; omega, List.forall_mem_append.2 ⟨fun y q => ⟨(b y q).1, s (by simp [(b y q).2])⟩,
    fun y q => ⟨(h2 y q).1, s (by simpa using .inl ⟨y, q, rfl⟩)⟩⟩, ?_⟩
  rw [List.map_append]
  exact List.nodup_append.2 ⟨c, h3, List.forall_mem_map.2 fun y q => List.forall_mem_map.2 fun z r e =>
    (h2 z r).2 (e ▸ (b y q).2)⟩
open M.ToyAnchors in
/-- a 3-of-4 spend passes each file of one table, with a run, on a clean list -/
theorem files_run : (ToyAnchors.T.Ok ∧ ∀ r ∈ ToyAnchors.T.rows, 1 ≤ r.lam) ∧ (All 1 (fun _ => [0, 1, 3]) ∧ All 2 (two [0, 1] [3, 3]) ∧
    All 3 (two [3, 0, 1] [0, 2, 1]) ∧ All 4 (two [0, 1] [3, 7])) ∧ Clean ToySizeRuns.H (list 1 (fun _ => [0, 1, 3]) ++
      list 2 (two [0, 1] [3, 3]) ++ list 3 (two [3, 0, 1] [0, 2, 1]) ++ list 4 (two [0, 1] [3, 7])) := ⟨T_ok, pass, clean⟩
open M.ToyAnchors in
/-- with the three members' runs nothing is forged (Sp, Eo); short quorums are refused -/
theorem files_honest : type_of% noForg ∧ type_of% refused := ⟨noForg, refused⟩
/-- all enrolments of one avk by one device are at one place -/
theorem owners_enrol_place (seed) (A A' : Shared) (π π') : UpTo H (A.calls H ++ A'.calls H)
    (Enrols T H S seed A π → Enrols T H S seed A' π' → A.avk H = A'.avk H → π = π') := upTo_iff.2 owners_enrol_eq
/-- and a single account (thr = 1) has another avk -/
theorem owners_enrol_single (seed) (A : Shared) (B : Roster) (π) : UpTo H ((A.pol H).calls ++ (B.pol H).calls)
    (Enrols T H S seed A π → B.thr = 1 → A.avk H ≠ B.avk H) := upTo_iff.2 fun c a b e => by
  have := (List.cons.inj (Prod.mk.inj (c.1 _ (.head _) _ (.tail _ (.head _)) e)).2).1
  have := a.2.1; simp only [Roster.pol] at *; omega
variable (hT : T.Ok)
include hT
theorem authority_true_display (Y : WForm) (R R' : Press) :
    UpTo H (Y.callsV (T.parOf Y.eff) H ++ R.calls T H ++ R'.calls T H) (AuthorityDisplay T H Y R R') := upTo_iff.2 <|
  lift (C := (AuthorityDisplay T · Y R R')) (fun _ i => authority_display hT i _ _ _) fun _ a _ => loc_authority_display a
theorem authority_one_tx (X Y : WForm) :
    UpTo H (X.callsV (T.parOf X.eff) H ++ Y.callsV (T.parOf Y.eff) H) (AuthorityTxEq T H X Y) := upTo_iff.2 <|
  lift (C := (AuthorityTxEq T · X Y)) (fun _ i => authority_tx_eq hT i _ _) fun _ a _ => loc_authority_tx_eq a
theorem authority_view_root (Y : WForm) (R : Press) (A : Roster) (β N) :
    UpTo H (Y.callsV (T.parOf Y.eff) H ++ R.calls T H ++ A.calls H ++ [(.ak, [A.avk H, β])]) (AuthorityRoster T H Y R A β N) :=
  upTo_iff.2 <| lift (C := (AuthorityRoster T · Y R A β N)) (fun _ i => authority_roster hT i _ _ _ _ _) fun _ a _ => loc_authority_roster a
theorem owners_seen_tx (ch) (R : Press) : UpTo H (M.calls T H ch ++ R.calls T H) (M.SeenTxMatch T H ch R) :=
  upTo_iff.2 (M.seen_tx_match hT)
theorem owners_one_name (ch) (R R' : Press) : UpTo H (M.calls T H ch ++ R.calls T H ++ R'.calls T H ++ R.nameCalls H ++
    R'.nameCalls H) (OwnersNoDouble T H ch R R') := upTo_iff.2 (owners_no_double hT)
variable (hl : ∀ r ∈ T.rows, 1 ≤ r.lam)
include hl
theorem authority_spend (Y : WForm) (e) (runs : List Press) (lost) (A : Roster) (β N f f' j) :
    UpTo H (Y.callsV (T.parOf Y.eff) H ++ evCalls T H Y.eff e ++ runs.flatMap (·.calls T H) ++ A.calls H ++
      Own.calls H (N, A.avk H, β) [f] ++ (Y.v j).ins.flatMap (·.calls H [f']))
      (AuthorityBacks T H S G Y e runs lost A β N f f' j) := upTo_iff.2 <|
  lift (C := (AuthorityBacks T · S G Y e runs lost A β N f f' j)) (fun _ i => authority_backs hT hl i _ _ _ _ _ _ _ _ _ _) fun _ a _ => loc_authority_backs a
end PrunedLedger.LedgerResults
