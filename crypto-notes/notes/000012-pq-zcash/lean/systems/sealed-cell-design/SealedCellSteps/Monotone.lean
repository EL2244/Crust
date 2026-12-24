import SealedCellSteps.Ledger
/-! A run stays a run when more hash inputs are allowed and the signature check accepts more. So a run whose check is cut down to the signatures that occur in it is a run under the full check. Conversely, every run is a run under some finite list of valid signatures. -/
namespace SealedCell
open TowerField Leaf
variable {E : Env} {P : Par} {Q Q' : Qy → Prop} {V : Dg → Dg → (Nat → K) → Prop}
theorem climb_vf {d x p} : ∀ n, climb { E with Vf := V } d x p n = climb E d x p n
  | 0 => rfl
  | n+1 => by simp only [climb, climb_vf n]; rfl
theorem tree_vf {f} : ∀ k o, tree { E with Vf := V } k f o = tree E k f o
  | 0, _ => rfl
  | k+1, _ => by simp only [tree, tree_vf k]; rfl
theorem treeQ_vf {f} : ∀ k o, treeQ { E with Vf := V } k f o = treeQ E k f o
  | 0, _ => rfl
  | k+1, _ => by simp only [treeQ, tree_vf, treeQ_vf k]
theorem BT.root_vf : ∀ b : BT, b.root { E with Vf := V } = b.root E
  | .leaf _ => rfl
  | .node l r => by simp only [BT.root, l.root_vf, r.root_vf]; rfl
theorem BT.qs_vf : ∀ b : BT, b.qs { E with Vf := V } = b.qs E
  | .leaf _ => rfl
  | .node l r => by simp only [BT.qs, BT.root_vf, l.qs_vf, r.qs_vf]
theorem Sg.Q_vf {g : Sg} : g.Q { E with Vf := V } = g.Q E := by simp only [Sg.Q, climbQ, climb_vf]; rfl
theorem PQ_vf {x w} : PQ { E with Vf := V } x w = PQ E x w := by simp only [PQ, Act.Q, climbQ, climb_vf]; rfl
theorem SgRel.mono {msg g s s'} (r : SgRel E msg g s s') (v : E.Vf g.kd msg g.sig → V g.kd msg g.sig) : SgRel { E with Vf := V } msg g s s' := by
  unfold SgRel at *; split
  · next a => rw [if_pos a] at r; exact ⟨r.1, (climb_vf 4).trans r.2.1, v r.2.2.1, r.2.2.2⟩
  · next a => rwa [if_neg a] at r
/-- V accepts the signature that this witness holds, if the signer is active and the signature passes E's check -/
def Sg.Kept (g : Sg) (E : Env) (V : Dg → Dg → (Nat → K) → Prop) (msg : Dg) : Prop := g.act → E.Vf g.kd msg g.sig → V g.kd msg g.sig
theorem SgRel.kept {msg g s s'} (r : SgRel E msg g s s') (v : g.Kept E V msg) : SgRel { E with Vf := V } msg g s s' := by
  by_cases a : g.act
  · exact r.mono (v a)
  · rw [SgRel, if_neg a] at *; exact r
theorem SgRun.kept {msg} : ∀ {l s s'}, SgRun E msg l s s' → (∀ g ∈ l, g.1.Kept E V msg) → SgRun { E with Vf := V } msg l s s'
  | [], _, _, r, _ => r
  | _ :: _, _, _, r, v => ⟨r.1.kept (v _ (.head _)), SgRun.kept r.2 fun g m => v g (.tail _ m)⟩
/-- a step of Au0 or Au is a step under any check that accepts the signatures of its witness -/
theorem ObjA.au0_kept {msg l s} (r : SgRun E msg l .empty s) (v : ∀ g ∈ l, g.1.Kept E V msg) (a : All Q (au0Q E msg l s)) : ObjA { E with Vf := V } Q (ev E (au0Out E msg s)) :=
  .au0 (E := { E with Vf := V }) (r.kept v) fun y m => a y (by simp only [au0Q, Sg.Q_vf] at m; exact m)
theorem ObjA.au_kept {kid} {w : AWit} (k : ObjA { E with Vf := V } Q kid) (r : AuRel E kid w) (v : w.g.Kept E V w.msg) (a : All Q (w.Q E)) : ObjA { E with Vf := V } Q (ev E (w.out E)) :=
  .au (E := { E with Vf := V }) k ⟨r.kid, r.part, r.ok, r.sg.kept v, r.close⟩ fun y m => a y (by simp only [AWit.Q, Sg.Q_vf] at m; exact m)
variable (q : ∀ y, Q y → Q' y) (v : ∀ k m s, E.Vf k m s → V k m s)
include v in
theorem SgRun.mono {msg} : ∀ {l s s'}, SgRun E msg l s s' → SgRun { E with Vf := V } msg l s s'
  | [], _, _, r => r
  | _ :: _, _, _, r => ⟨r.1.mono (v _ _ _), SgRun.mono r.2⟩
include q
theorem Td.mono : Td E Q → Td { E with Vf := V } Q' := fun ⟨a, b, c, d⟩ => ⟨a, b, q _ c, d⟩
theorem ObjP.mono {y} : ObjP E Q y → ObjP { E with Vf := V } Q' y := Or.imp (fun ⟨x, w, r, a, e⟩ =>
  have s : ∀ {a b c d e f}, Step E a b c d e f → Step { E with Vf := V } a b c d e f := fun s => ⟨s.S1, s.S2.imp_right (climb_vf _).trans, s.O, s.B⟩
  ⟨x, w, ⟨r.start, s r.act0, s r.act1, r.rk, r.fin⟩, fun y m => q y (a y (PQ_vf ▸ m)), e⟩) (Td.mono q)
theorem Tw.mono {A A' y} (a : ∀ y, A y → A' y) (t : Tw E Q A y) : Tw { E with Vf := V } Q' A' y := by
  induction t with
  | zero => exact .zero
  | p o => exact .p (o.mono q)
  | au b c => exact .au (a _ b) (q _ c)
  | other b c => exact .other (q _ b) c
  | sn _ _ c l r => exact .sn l r (q _ c)
  | left _ c i => exact .left i (q _ c)
  | right _ c i => exact .right i (q _ c)
  | td t => exact .td (t.mono q)
theorem Tx.OK.mono {A A' x} {t : Tx} (a : ∀ y, A y → A' y) (h : t.OK E P Q A x) : t.OK { E with Vf := V } P Q' A' x :=
  ⟨h.c1, h.c2, h.c3.imp (fun ⟨b, c⟩ => ⟨fun d m => (b d m).mono q, a _ c⟩) fun ⟨L, b, c, d, e⟩ =>
    ⟨L, b, BT.root_vf _ ▸ c.mono q a, fun y m => q y (d y (BT.qs_vf _ ▸ m)), q _ e⟩, h.tok, fun y m => q y (h.q y m)⟩
include v
theorem ObjA.mono {y} (h : ObjA E Q y) : ObjA { E with Vf := V } Q' y := by
  induction h with
  | null => exact .null
  | td t => exact .td (t.mono q)
  | j _ _ r a i j => exact .j i j r fun y m => q y (a y m)
  | au0 r a => exact .au0 (r.mono v) fun y m => q y (a y (by simp only [au0Q, Sg.Q_vf] at m; exact m))
  | au _ r a i => exact .au i ⟨r.kid, r.part, r.ok, r.sg.mono (v _ _ _), r.close⟩ fun y m => q y (a y (by simp only [AWit.Q, Sg.Q_vf] at m; exact m))
theorem Reach.mono {s} (r : Reach E P Q (ObjA E Q) s) : Reach { E with Vf := V } P Q' (ObjA { E with Vf := V } Q') s := by
  induction r with
  | init => exact .init
  | tx t _ a b c i => exact .tx t i (a.mono q fun _ => ObjA.mono q v) b c
  | openOnly a b _ c i => exact .openOnly a b i c
  | close a b c d _ e f g h i j k => exact tree_vf (V := V) E.depth 0 ▸ .close (E := { E with Vf := V }) a b c d k e f g h i fun y m => q y (j y (treeQ_vf (V := V) E.depth 0 ▸ m))
omit q v
abbrev Triple := Dg × Dg × (Nat → K)
/-- the check that accepts just the listed signatures -/
abbrev Env.cut (E : Env) (L : List Triple) : Env := { E with Vf := fun k m s => (k, m, s) ∈ L }
def Valid (E : Env) (L : List Triple) : Prop := ∀ t ∈ L, E.Vf t.1 t.2.1 t.2.2
theorem Valid.app {L M} (a : Valid E L) (b : Valid E M) : Valid E (L ++ M) := List.forall_mem_append.2 ⟨a, b⟩
theorem SgRel.cut {msg g s s'} (r : SgRel E msg g s s') : ∃ L, Valid E L ∧ SgRel (E.cut L) msg g s s' := by
  by_cases a : g.act
  · have v : E.Vf g.kd msg g.sig := by rw [SgRel, if_pos a] at r; exact r.2.2.1
    exact ⟨[(g.kd, msg, g.sig)], List.forall_mem_singleton.2 v, r.mono fun _ => .head _⟩
  · refine ⟨[], nofun, ?_⟩; rw [SgRel, if_neg a] at *; exact r
theorem SgRun.cut {msg} : ∀ {l s s'}, SgRun E msg l s s' → ∃ L, Valid E L ∧ SgRun (E.cut L) msg l s s'
  | [], _, _, r => ⟨[], nofun, r⟩
  | _ :: _, _, _, r => have ⟨L, a, b⟩ := r.1.cut; have ⟨M, c, d⟩ := SgRun.cut r.2
    ⟨L ++ M, a.app c, b.mono (List.mem_append_left _), SgRun.mono (E := E.cut M) (fun _ _ _ => List.mem_append_right _) d⟩
theorem ObjA.left {L y} (M) (h : ObjA (E.cut L) Q y) : ObjA (E.cut (L ++ M)) Q y := h.mono (fun _ => id) fun _ _ _ => List.mem_append_left _
theorem ObjA.right {M y} (L) (h : ObjA (E.cut M) Q y) : ObjA (E.cut (L ++ M)) Q y := h.mono (fun _ => id) fun _ _ _ => List.mem_append_right _
theorem ObjA.cut {y} (h : ObjA E Q y) : ∃ L, Valid E L ∧ ObjA (E.cut L) Q y := by
  induction h with
  | null => exact ⟨[], nofun, .null⟩
  | td t => exact ⟨[], nofun, .td (t.mono fun _ => id)⟩
  | j _ _ r a i j => obtain ⟨L, b, i⟩ := i; obtain ⟨M, c, j⟩ := j; exact ⟨L ++ M, b.app c, .j (i.left M) (j.right L) r a⟩
  | au0 r a => obtain ⟨L, b, r⟩ := r.cut; exact ⟨L, b, .au0 r fun y m => a y (by simp only [au0Q, Sg.Q_vf] at m; exact m)⟩
  | au _ r a i =>
    obtain ⟨L, b, i⟩ := i; obtain ⟨M, c, g⟩ := r.sg.cut
    exact ⟨L ++ M, b.app c, .au (i.left M) ⟨r.kid, r.part, r.ok, g.mono (List.mem_append_right _), r.close⟩ fun y m => a y (by simp only [AWit.Q, Sg.Q_vf] at m; exact m)⟩
theorem Tw.cut {y} (t : Tw E Q (ObjA E Q) y) : ∃ L, Valid E L ∧ Tw (E.cut L) Q (ObjA (E.cut L) Q) y := by
  induction t with
  | zero => exact ⟨[], nofun, .zero⟩
  | p o => exact ⟨[], nofun, .p (o.mono fun _ => id)⟩
  | au b c => obtain ⟨L, a, b⟩ := b.cut; exact ⟨L, a, .au b c⟩
  | other b c => exact ⟨[], nofun, .other b c⟩
  | sn _ _ c l r =>
    obtain ⟨L, a, l⟩ := l; obtain ⟨M, b, r⟩ := r
    exact ⟨L ++ M, a.app b, .sn (Tw.mono (E := E.cut L) (fun _ => id) (fun _ => .left M) l) (Tw.mono (E := E.cut M) (fun _ => id) (fun _ => .right L) r) c⟩
  | left _ c i => obtain ⟨L, a, i⟩ := i; exact ⟨L, a, .left i c⟩
  | right _ c i => obtain ⟨L, a, i⟩ := i; exact ⟨L, a, .right i c⟩
  | td t => exact ⟨[], nofun, .td (t.mono fun _ => id)⟩
theorem Tx.OK.cut {x} {t : Tx} (h : t.OK E P Q (ObjA E Q) x) : ∃ L, Valid E L ∧ t.OK (E.cut L) P Q (ObjA (E.cut L) Q) x := by
  obtain ⟨b, c⟩ | ⟨S, b, c, d, e⟩ := h.c3
  · obtain ⟨L, a, c⟩ := c.cut; exact ⟨L, a, h.c1, h.c2, .inl ⟨fun d m => (b d m).mono fun _ => id, c⟩, h.tok, h.q⟩
  · obtain ⟨L, a, c⟩ := c.cut; exact ⟨L, a, h.c1, h.c2, .inr ⟨S, b, BT.root_vf _ ▸ c, fun y m => d y (BT.qs_vf _ ▸ m), e⟩, h.tok, h.q⟩
/-- every run is a run under some finite list of valid signatures; the statement does not say that the witnesses hold them -/
theorem Reach.cut {s} (r : Reach E P Q (ObjA E Q) s) : ∃ L, Valid E L ∧ Reach (E.cut L) P Q (ObjA (E.cut L) Q) s := by
  induction r with
  | init => exact ⟨[], nofun, .init⟩
  | tx t _ a b c i =>
    obtain ⟨L, d, i⟩ := i; obtain ⟨M, e, a⟩ := a.cut
    exact ⟨L ++ M, d.app e, .tx t (i.mono (fun _ => id) fun _ _ _ => List.mem_append_left _) (Tx.OK.mono (E := E.cut M) (fun _ => id) (fun _ => .right L) a) b c⟩
  | openOnly a b _ c i => obtain ⟨L, d, i⟩ := i; exact ⟨L, d, .openOnly a b i c⟩
  | close a b c d _ e f g h i j k =>
    obtain ⟨L, v, k⟩ := k
    exact ⟨L, v, tree_vf E.depth 0 ▸ .close (E := E.cut L) a b c d k e f g h i fun y m => j y (treeQ_vf E.depth 0 ▸ m)⟩
end SealedCell
