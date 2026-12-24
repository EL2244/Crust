import Proof.FixedOpenings
import Proof.PathColumns
import Proof.StepInterfaces
import RecursiveGate.ClosedLift
/-! One step on single calls: chains of whole messages, tables along fixed routes; step bounds from any log. -/
open Finset Classical
set_option maxRecDepth 8000
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum TowerProofs.Rows.instDecidableEqD TowerProofs.Rows.instDecidableEqIn TowerProofs.Rows.instDecidableEqOut Option.instDecidableEq
namespace ReadStatement
open TowerProofs TowerField Rows RecursiveGate RecursiveGate.CipherLift
open TowerProofs.BlakeCipher (ρ low outp rho1 card_O)
open ChildLayoutSteps (Cell)
open RecursiveVerifier.Tag (Wf)
open RecursiveVerifier.WholeMessageStep (Wi ms Lay ver)
local notation "wd4" => RecursiveVerifier.WholeMessageStep.w4
theorem plain_iff {u : Call} : plain u.t u.lf = true ↔ Wf (zc u).ct ∧ (fg (zc u) 3 → u.t = 0) := decide_eq_true_iff.trans (and_congr_left' ⟨fun h => ⟨rfl, rfl, h⟩, (·.2.2)⟩)
theorem zc_inj {u v} (e : zc u = zc v) : u = v := congrArg (fun z : In => (⟨⟨z.ct.c⟩, ⟨z.ct.d⟩, eW.symm z.cv, eW.symm z.m0, eW.symm z.m1⟩ : Call)) e
def Leaf (A : Call → W → Prop) (r : List (Fin 3)) (w : ℕ) (d : D) (c : List K) : Prop := ∃ l, Pth A (r ++ .replicate (w / 8) 0) (eW.symm d) l ∧ c = Rn w fun j => ((raw l).getD (at8 j) 0).toBitVec
def Opa (A : Call → W → Prop) (y : ℕ × ℕ × ℕ) (z : Wi) (q : ℕ) := Leaf A (toB (y.1 - 1) (q / 2 ^ y.2.1) 4 0 ((y.1 + 15) / 16) ++ sides y.2.1 q) y.2.2 (wd4 (ms z) 4)
variable (L : Log In Cell)
def Ad (u : Call) (e : W) : Prop := plain u.t u.lf ∧ Lo L (zc u) (eW e)
/-- messages whose first eight words are read below the root call -/
def Nw (z : In) (x : Wi) : Prop := IsNew L z x ∧ ∀ o ∈ [0, 4], sig.Named L (sig.W z) none (wd4 (ms x) o)
def Wl : Log Wi Cell := fun e => ∃ n, L n ∧ Nw L n.1 e.1 ∧ e.2 = ou n
variable {L} {P : Option In → D → Prop} {α : Type} {N : Lay} {x : N.X}
theorem ad_one (hc : ¬ sig.Col L) (u v e) (a : Ad L u e) (b : Ad L v e) : u = v := have ⟨_, m, p⟩ := a.2; have ⟨_, o, q⟩ := b.2
  zc_inj (congrArg Prod.fst (Sig.uniq hc m o ((if_pos (plain_iff.1 a.1).1).trans (if_pos (plain_iff.1 b.1).1).symm) (p.trans q.symm)))
theorem opa_one (hc : ¬ sig.Col L) {y z q c c'} : Opa (Ad L) y z q c → Opa (Ad L) y z q c' → c = c' := by rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; rw [a.one (ad_one hc) b]
theorem rch {n} (w : Wf n.1.ct) (m : L n) (h : sig.Named L P none (low (n.2 0))) : sig.Reach L P n := Sig.Named.reach (σ := sig) (by simpa only [w, if_true] using h) m
theorem win3 (u : Call) (i : Fin 3) : sig.W (zc u) none (eW [u.k, u.p, u.q][i]) := by fin_cases i; exacts [mem_insert_self .., mem_insert_of_mem (mem_insert_self ..), mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))]
theorem ad_rch {u e} (n : sig.Named L P none (eW e)) : Ad L u e → Ad (sig.Reach L P) u e ∧ ∀ i : Fin 3, sig.Named L P none (eW [u.k, u.p, u.q][i]) := fun ⟨a, s, m, q⟩ =>
  have r := rch (n := (_, s)) (plain_iff.1 a).1 m (q ▸ n); ⟨⟨a, s, r, q⟩, fun i => .inr ⟨_, r, win3 u i⟩⟩
theorem opa_cl {y z} (h : sig.Named L P none (wd4 (ms z) 4)) : Opa (Ad (sig.Reach L P)) y z = Opa (Ad L) y z := funext₂ fun _ _ => propext <| exists_congr fun _ => and_congr_left'
  ⟨.mono fun _ _ => .imp_right (.imp fun _ => .imp_left Sig.Reach.mem), fun p => p.imp (N := fun e => sig.Named L P none (eW e)) (fun _ _ _ => ad_rch) h⟩
theorem Nw.cl {z m} (a : Nw L z m) (n : ∀ c d, sig.W z c d → sig.Named L P c d) : Nw (sig.Reach L P) z m ∧ ∀ o ∈ [0, 4], sig.Named L P none (wd4 (ms m) o) :=
  ⟨⟨⟨a.1.1, a.1.2.cl (n _)⟩, by unfold Sig.Named; rw [Sig.reach_reach n]; exact a.2⟩, fun o u => (a.2 o u).elim (n _ _) fun ⟨e, r, w⟩ => .inr ⟨e, r.trans n, w⟩⟩
theorem tx_cl {l z} (h : N.Tx (Wl L) x l z) (n : sig.Named L P none (wd4 (ms z) 0)) : N.Tx (Wl (sig.Reach L P)) x l z ∧ sig.Named L P none N.key ∧ ∀ e ∈ l, sig.Named L P none (wd4 (ms e.1) 4) := by
  induction h with
  | start a b => exact ⟨.start a b, b ▸ n, nofun⟩
  | more _ m a b i =>
    obtain ⟨u, p, q, e⟩ := m; have r := rch q.1.2.wf p (by rwa [a, RecursiveVerifier.WholeMessageStep.dg, e] at n); have c := q.cl fun _ _ w => .inr ⟨_, r, w⟩; have i := i (c.2 0 (.head _))
    exact ⟨.more i.1 ⟨u, r, c.1, e⟩ a b, i.2.1, List.forall_mem_cons.2 ⟨c.2 4 (by simp), i.2.2⟩⟩
theorem wl_col (hc : ¬ sig.Col L) : ¬ RecursiveVerifier.WholeMessageStep.sig.Col (Wl L) := fun ⟨_, _, ⟨u, m, p, q⟩, ⟨v, o, r, s⟩, x, _, d⟩ => by
  cases Sig.uniq hc m o ((if_pos p.1.2.wf).trans (if_pos r.1.2.wf).symm) (show (ou u 0).lo = (ou v 0).lo from q ▸ s ▸ d); exact x (Prod.ext (p.1.uniq hc r.1) (q.trans s.symm))
theorem bad_fm {ε Op un Φ τ y} {p : IOP (List Wi) Cell (List K) α} : ∀ {t T}, (fm N Op un).badAt ε Φ τ y p t T → N.fmt.badAt ε Φ τ y p t T := by
  induction p with
  | ret | rej => exact id
  | send _ _ i => exact fun ⟨m, t, e, b⟩ => ⟨m, t, e, i m b⟩
  | commit _ _ i => exact fun ⟨m, t, e, b⟩ => ⟨m, t, e, i b⟩
  | coin _ _ i => exact Or.imp_right fun ⟨m, t, e, b⟩ => ⟨m, t, e, i m b⟩
  | read _ _ _ i => exact fun ⟨m, e, b⟩ => ⟨m, e, i m b⟩
variable (N) (s : N.X → ℕ → ℕ × ℕ × ℕ) (p : N.X → IOP (List K) Cell (List K) α) (Φ : N.X → List (Tab (List K)) → α → Prop) (ε : ℝ)
def Bad (L : Log In Cell) (n : In × Cell) : Prop := (¬ sig.Col L ∧ ∃ x t m, Nw L n.1 m ∧ N.fmt.Chain (Wl L) x t m ∧ N.fmt.badAt ε (Φ x) (fun l r i => pick (Opa (Ad L) (s x l) r i)) (ou n) (ver (p x)) t []) ∨
  Wf n.1.ct ∧ low (n.2 0) = N.key
variable {N s p Φ ε} {D : Finset (In × Cell)}
/-- off the bad event an accepted run has its conclusion on the tables along the routes -/
theorem readout (h : ¬ sig.Rb (Bad N s p Φ ε) D) (sf : (p x).Safe ε (Φ x) []) (one : ∀ j, N.cm x (j + 1) = true → N.en x j = true) {G a} (c : AccStrict N (Wl (· ∈ D)) x (fun l => Opa (Ad (· ∈ D)) (s x l)) (p x) G a) :
    ∃ (r : List Wi) (b : List K), Φ x (r.mapIdx fun l z i => pick (Opa (Ad (· ∈ D)) (s x l) z i)) a ∧ Tc G (p x) b b 0 (r.map fun z => wd4 (ms z) 4) a := by
  have hc : ¬ sig.Col (· ∈ D) := fun c => h (.inl c)
  obtain ⟨o, c⟩ := c; obtain ⟨t, u, v, -⟩ := ExStrict.acc (Op := fun x l => Opa (Ad (· ∈ D)) (s x l)) (fun _ _ _ _ _ _ => opa_one hc) one (fun e ⟨n, m, q, r⟩ k => h (.inr ⟨n, m, .inr ⟨q.1.2.wf, by rwa [RecursiveVerifier.WholeMessageStep.dg, r] at k⟩⟩)) c [] [] rfl rfl rfl fun _ k => .start (k.2 rfl) k.1
  refine ⟨roots t, _, (Fmt.acc_split _ (ε := ε) (Φ := Φ x) (wl_col hc) (p := ver (p x)) (pre := []) (.send u.1) fun _ => RecursiveVerifier.WholeMessageStep.norm_safe _ sf).resolve_right ?_, v⟩
  rintro ⟨t, z, _, ⟨l, k, e⟩, ⟨n, m, q, rfl⟩, b⟩; have c := q.cl fun _ _ => .inl; have k := tx_cl k (q.2 0 (.head _))
  refine h (.inr ⟨n, m, .inl ⟨fun k => hc (k.mono fun _ => Sig.Reach.mem), x, t, z, c.1, ⟨l, k.1, e⟩, N.fmt.badAt_congr (fun j r g => funext fun i => congrArg (fun f => pick (f i)) (opa_cl ?_).symm) (bad_fm b)⟩⟩)
  have g := List.mem_of_getElem? g; rw [show t = _ from e, roots_append] at g
  obtain rfl | y : r = z ∨ r ∈ l.map (·.1) := (List.mem_append.1 g).elim (fun m => .inr (Lay.st_mem l (.inl m))) fun m => (List.mem_append.1 (RecursiveVerifier.WholeMessageStep.seg_mem m)).elim (fun m => .inr (Lay.st_mem l (.inr m))) fun m => .inl (List.mem_singleton.1 m)
  · exact q.2 4 (by simp)
  · obtain ⟨e, m, rfl⟩ := List.mem_map.1 y; exact k.2.2 e m
theorem bstep {R : Finset (In × Cell) → Prop} {u v : ℝ} (hu : 1 / 2 ^ 152 ≤ u) (hv : 0 ≤ v) (f : ∀ D z, ¬ R D → (#{c | R (insert (z, c) D)} : ℝ) ≤ (u + v * #D) * Fintype.card Cell)
    (k : ∀ D n, ¬ R D → sig.dg n ∉ sig.L1 D n.1 → R (insert n D) → Wf n.1.ct) : bun.ideal.Step R (2 ^ 131) (ρ * u) (ρ * v) := by
  have ro : 2 ^ 131 * 257 < Fintype.card Out ∧ (Fintype.card Out : ℝ) ≤ ρ * (Fintype.card Out - (2 ^ 131 : ℕ) * (257 : ℕ) * (257 : ℕ) : ℝ) := by
    rw [card_O]; set_option exponentiation.threshold 600 in norm_num [ρ]
  have rp := rho_pow ro.1 (by omega) ro.2 (zero_le_one.trans rho1)
  refine bun.step (le_trans (by positivity) hu) hv ro.1 rp.1 rp.2 f fun D _ y _ n => le_trans (Nat.cast_le.2 (card_le_card fun x m => mf.2 ⟨mem_univ _, ?_⟩)) (RecursiveVerifier.Tag.Lay.wf_density.trans (mul_le_mul_of_nonneg_right (hu.trans (le_add_of_nonneg_right (by positivity))) (by positivity)))
  obtain ⟨f, c, -, b⟩ := (mf.1 m).2
  have : Wf (bun.own (_, x)).1.ct := by_contra fun g => g (k D _ n (fun u => by
    simp only [Sig.L1, Sig.forb, if_neg g, Option.elim_some, mem_union, mem_biUnion, notMem_empty, false_or, or_false] at u
    obtain ⟨e, me, u⟩ := u; split_ifs at u with a b b; cases b; cases u; exact f e me (Option.some.inj b); cases u) b)
  unfold bun own at this; dsimp only at this; split at this <;> exact this
theorem ou_card {q : Cell → Prop} (z) : #{c | q (ou (z, c))} ≤ #{c | q c} := card_le_card_of_injOn (Equiv.piCongrRight fun _ => outp z.cv) (fun _ m => mf.2 ⟨mem_univ _, (mf.1 m).2⟩) (Equiv.injective _).injOn
theorem rb_step {B : Log In Cell → In × Cell → Prop} {u v : ℝ} (h : 1 / 2 ^ 152 ≤ u ∧ ε + 3 / 2 ^ 256 ≤ u ∧ 4 / 2 ^ 256 ≤ v) (b : ∀ L z, (#{y | B L (z, y)} : ℝ) ≤ ε * Fintype.card Cell) (w : ∀ L n, B L n → Wf n.1.ct) :
    bun.ideal.Step (sig.Rb B) (2 ^ 131) (ρ * u) (ρ * v) := bstep h.1 (le_trans (by positivity) h.2.2) (fun D z n => (wt.fwd b D z n).trans (mul_le_mul_of_nonneg_right (add_le_add (by linarith [h.2.1]) (mul_le_mul_of_nonneg_right (by linarith [h.2.2]) (by positivity))) (by positivity)))
  fun D n a y r => w _ _ (((Sig.flip y).1 r).resolve_left a)
theorem bad_card (e0 : 0 ≤ ε) (L z) : (#{y | Bad N s p Φ ε L (z, y)} : ℝ) ≤ (ε + 1 / 2 ^ 256) * Fintype.card Cell := by
  rw [add_mul]; refine le_trans ?_ (add_le_add (a := ((#{y | Bad N s p Φ ε L (z, y) ∧ low (y 0) ≠ N.key} : ℕ) : ℝ)) (Fmt.card_of_ex e0 ?_) (wt.hp z N.key))
  · rw [← Nat.cast_add]; exact Nat.cast_le.2 ((card_le_card fun y m => by simp only [mem_union, mf, mem_univ, true_and] at m ⊢; tauto).trans (card_union_le _ _))
  rintro _ ⟨⟨c, x, t, m, a, h, -⟩ | a, n⟩; swap; exact (n a.2).elim
  refine le_trans (le_trans (Fmt.card_mono ?_) (Nat.cast_le.2 (ou_card z))) (N.fmt.badAt_density e0 (Φ x) (fun l r i => pick (Opa (Ad L) (s x l) r i)) (ver (p x)) t [])
  rintro y ⟨⟨-, _, _, _, a', h', b⟩ | a, n⟩; swap; exact (n a.2).elim
  cases a.1.uniq c a'.1; obtain ⟨rfl, rfl⟩ := N.fmt.chain_uniq (wl_col c) h h'; exact b
/-- a collision-free log that names no key has no bad event -/
theorem bad_key (hc : ¬ sig.Col (· ∈ D)) (h : sig.Rb (Bad N s p Φ ε) D) : N.key ∈ D.biUnion (sig.forb none) := by
  obtain ⟨n, m, ⟨-, x, _, z, q, ⟨l, k, -⟩, -⟩ | a⟩ := h.resolve_left hc
  · exact mem_biUnion.2 ((tx_cl k (q.2 0 (.head _))).2.1.elim (⟨n, m, mem_union_right _ ·⟩) fun ⟨e, r, w⟩ => ⟨e, r.mem.mem, mem_union_right _ w⟩)
  · exact mem_biUnion.2 ⟨n, m, mem_union_left _ (by simp only [a.1, if_true, a.2, mem_singleton])⟩
/-- CipherLift.lift as a step bound -/
theorem lift_step {R : Finset (Wi × Cell) → Prop} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (f : ∀ D x, ¬ R D → (#{c | R (insert (x, c) D)} : ℝ) ≤ (u + v * #D) * Fintype.card Cell) :
    bun.ideal.Step (fun D => sig.Col (· ∈ D) ∨ R (CipherLift.W D)) (2 ^ 131) (ρ * (u + 1 / 2 ^ 152)) (ρ * (v + 4 / 2 ^ 256)) := by
  have k : ∀ D n, ¬ (sig.Col (· ∈ D) ∨ R (CipherLift.W D)) → sig.dg n ∉ sig.L1 D n.1 → sig.Col (· ∈ insert n D) ∨ R (CipherLift.W (insert n D)) → Wf n.1.ct ∧ R (insert (epsilon (IsNew (· ∈ D) n.1), ou n) (CipherLift.W D)) := fun D n h y r => by
    have r := r.resolve_left fun c => h (.inl (Sig.col_insert y c))
    have x : ∃ x, IsNew (· ∈ D) n.1 x := by_contra fun x => h (.inr (by rwa [show CipherLift.W (insert n D) = CipherLift.W D from Finset.ext fun e => (W_ins y e).trans (or_iff_right fun z => x ⟨_, z.1⟩)] at r))
    have x := epsilon_spec x
    exact ⟨x.2.wf, by rwa [show CipherLift.W (insert n D) = insert (epsilon (IsNew (· ∈ D) n.1), ou n) (CipherLift.W D) from Finset.ext fun e => (W_ins y e).trans ((or_congr_left ⟨fun z => Prod.ext (z.1.uniq (h <| .inl ·) x) z.2, by rintro rfl; exact ⟨x, rfl⟩⟩).trans mem_insert.symm)] at r⟩
  refine bstep (le_add_of_nonneg_left hu) (by positivity) (fun D z h => ?_) fun D n a b c => (k D n a b c).1
  have a : (#(sig.L1 D z) : ℝ) ≤ 3 + 4 * #D := by exact_mod_cast Sig.L1_card wt.hw wt.h0 D z
  have b : (#(CipherLift.W D) : ℝ) ≤ #D := Nat.cast_le.2 (W_card (h <| .inl ·))
  have c := add_le_add (Sig.hit_card wt.hp z (sig.L1 D z)) ((Nat.cast_le.2 (ou_card (q := fun c => R (insert (epsilon (IsNew (· ∈ D) z), c) (CipherLift.W D))) z)).trans (f _ _ (h <| .inr ·)))
  rw [← Nat.cast_add, ← add_mul] at c
  refine le_trans (Nat.cast_le.2 ((card_le_card fun c m => ?_).trans (card_union_le _ _))) (c.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left b hv]) (by positivity)))
  simp only [mem_union, mf, mem_univ, true_and] at m ⊢; exact or_iff_not_imp_left.2 fun g => (k D (z, c) h g m).2
end ReadStatement
