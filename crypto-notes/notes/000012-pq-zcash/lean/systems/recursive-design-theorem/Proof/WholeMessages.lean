import Proof.SingleCallSteps
/-! Whole messages on calls of C: their blocks lie on the routes; the node's primitives open along them. -/
set_option linter.deprecated false
namespace ReadStatement
open TowerProofs TowerField RecursiveGate RecursiveGate.CipherLift List
open ChildLayoutSteps (Cell)
open RecursiveVerifier.WholeMessageStep (Wi ms)
local notation "wd4" => RecursiveVerifier.WholeMessageStep.w4
def Ac (f : Cf) (C : Set Call) (u : Call) (e : W) : Prop := (u ∈ C ∧ (f u).1 = e) ∧ plain u.t u.lf
variable {f : Cf} {C : Set Call} {k : Leaf.Dg} {m : List K}
theorem ac_bk {b v} (h : b ≤ (m.length - 1) / 8) (c : ofCu (bk m b v) ∈ C) : Ac f C (ofCu (bk m b v)) (ofD (lo (cf f) (bk m b v))) := have ⟨a, _, _, r, _⟩ := bk_z v h
  ⟨⟨c, rfl⟩, plain_iff.2 ⟨a, fun g => by have := r.symm.trans g; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this; exact congrArg (fun n => (⟨Leaf.n64 n⟩ : U)) (Nat.div_eq_of_lt (by omega))⟩⟩
theorem chn_pth {a i} : ∀ j, i ≤ j → a + j ≤ (m.length - 1) / 8 → let y := chn (cf f) k m a j; (∀ u ∈ y.1 :: y.2, ofCu u ∈ C) →
    ∃ l, Pth (Ac f C) (replicate (j - i) 0) (ofD (lo (cf f) y.1)) l ∧ ∀ x ≤ j - i, ∃ v, l[x]? = some (ofCu (bk m (a + i + x) v))
  | 0, e, h => fun c => by cases Nat.le_zero.1 e; exact ⟨_, .nil (ac_bk h (c _ (.head _))), fun x u => by cases Nat.le_zero.1 u; exact ⟨_, rfl⟩⟩
  | j + 1, e, h => fun c => by
    have t := ac_bk (f := f) h (c _ (.head _))
    obtain e | rfl := Nat.lt_or_eq_of_le e; swap; rw [Nat.sub_self]; exact ⟨_, .nil t, fun x u => by cases Nat.le_zero.1 u; exact ⟨_, rfl⟩⟩
    obtain ⟨l, p, q⟩ := chn_pth j (by omega : i ≤ j) (by omega) fun u y => c u (.tail _ y); have n := p.len; rw [length_replicate] at n
    rw [show j + 1 - i = j - i + 1 by omega]; refine ⟨_, .cons t p, fun x u => ?_⟩
    obtain u | rfl := Nat.lt_or_eq_of_le u; rw [getElem?_append_left (by omega)]; exact q x (by omega)
    exact ⟨_, by rw [← n, getElem?_concat_length, n, show a + i + (j - i + 1) = a + (j + 1) by omega]⟩
theorem tr_pth {b} (e : b ≤ (m.length - 1) / 8) : ∀ h a n g, n ≤ 2 ^ h → 16 * a ≤ b → b < 16 * (a + max n 1) → let y := tr (cf f) k m h a n g; (∀ u ∈ y.1 :: y.2, ofCu u ∈ C) →
    ∃ l, Pth (Ac f C) (toB ((m.length - 1) / 8) b h a n) (ofD (lo (cf f) y.1)) l ∧ ∀ x ≤ min (16 * (b / 16) + 15) ((m.length - 1) / 8) - b, ∃ v, l[x]? = some (ofCu (bk m (b + x) v))
  | 0, a, n, g, l, x, y => fun c => by
    obtain ⟨l, p, q⟩ := chn_pth (i := b - 16 * a) _ (by omega) (by omega) c
    exact ⟨l, by rw [toB, show min (16 * a + 15) ((m.length - 1) / 8) - b = min 15 ((m.length - 1) / 8 - 16 * a) - (b - 16 * a) by omega]; exact p, fun x u => by rw [show b + x = 16 * a + (b - 16 * a) + x by omega]; exact q x (by omega)⟩
  | h + 1, a, n, g, l, x, y => by
    unfold RecursiveGate.tr toB; split; exact tr_pth e h a n g ‹_› x y
    dsimp only; intro c; have := Nat.two_pow_pos h
    have t : ∀ p q, ofCu (0, lfK 64 (20 + 8 * g.toNat), k, p, q) ∈ C → Ac f C _ (ofD (lo (cf f) (0, lfK 64 (20 + 8 * g.toNat), k, p, q))) := fun p q c => ⟨⟨c, rfl⟩, plain_iff.2 ⟨(lf_z (x := (k, p, q)) (by cases g <;> decide)).1, fun _ => rfl⟩⟩
    have up : ∀ {l : List Call} {x : ℕ} {u v}, l[x]? = some u → (l ++ [v])[x]? = some u := fun e => (getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e
    split
    · obtain ⟨l, p, q⟩ := tr_pth e h a (2 ^ h) false le_rfl x (by omega) fun u y => c u (by simp only [mem_cons, mem_append] at y ⊢; tauto)
      exact ⟨_, .cons (t _ _ (c _ (.head _))) p, fun x u => (q x u).imp fun _ => up⟩
    · obtain ⟨l, p, q⟩ := tr_pth e h (a + 2 ^ h) (n - 2 ^ h) false (by omega) (by omega) (by omega) fun u y => c u (by simp only [mem_cons, mem_append] at y ⊢; tauto)
      exact ⟨_, .cons (t _ _ (c _ (.head _))) p, fun x u => (q x u).imp fun _ => up⟩
variable {e : Wi × Cell} (h : WB (cf f) (ofCu · ∈ C) e)
include h
theorem wb_pth {b} : let n := (ms e.1).length; b ≤ (n - 1) / 8 → ∃ l, Pth (Ac f C) (toB ((n - 1) / 8) b 4 0 ((n + 127) / 128)) (eW.symm (RecursiveVerifier.WholeMessageStep.dg e)) l ∧
    ∀ x ≤ min (16 * (b / 16) + 15) ((n - 1) / 8) - b, ∃ v, l[x]? = some (ofCu (bk (ms e.1) (b + x) v)) := fun l => by
  have n : (ms e.1).length ≤ 2048 := e.1.2.2
  rw [show RecursiveVerifier.WholeMessageStep.dg e = cD (lo (cf f) (top (cf f) (uD e.1.1) (ms e.1)).1) by rw [RecursiveVerifier.WholeMessageStep.dg, h.1, RecursiveGate.lo, (top_ps h).1.2]; rfl]
  exact tr_pth l 4 0 _ true (by omega) (by omega) (by omega) h.2
/-- a message of one chunk: its blocks in turn -/
theorem wb_one {n} (l : n < 16 ∧ ((ms e.1).length - 1) / 8 = n) : ∃ u t, Pth (Ac f C) (replicate n 0) (eW.symm (RecursiveVerifier.WholeMessageStep.dg e)) (u :: t) ∧ u.q = eW.symm (wd4 (ms e.1) 4) ∧ ∀ j < 8 * (n + 1), ((raw (u :: t)).getD (at8 j) 0).toBitVec = (ms e.1).getD j 0 := by
  obtain ⟨s, p, q⟩ := wb_pth h (Nat.zero_le _); rw [l.2] at p q
  have : ∀ h c, c ≤ 1 → toB n 0 h 0 c = replicate n 0 := fun h c u => by induction h with | zero => rw [toB]; congr 1; omega | succ h i => rw [toB, if_pos (u.trans (Nat.two_pow_pos h)), i]
  rw [this _ _ (by omega)] at p; obtain ⟨v, z⟩ := q 0 (by omega); cases s <;> cases z
  refine ⟨_, _, p, rfl, fun j u => ?_⟩
  obtain ⟨v, z⟩ := q (j / 8) (by omega); rw [at8, add_assoc, raw_at (by omega) _ _ _ z, zero_add]
  conv_rhs => rw [← Nat.div_add_mod j 8]
  have := Nat.mod_lt j (show 0 < 8 by omega); generalize j % 8 = r at *; interval_cases r <;> rfl
omit h
theorem pth_rch {L : Log Rows.In Cell} {r d l P} (p : Pth (Ad L) r d l) (n : sig.Named L P none (eW d)) : ∀ u ∈ l, ∀ i : Fin 3, sig.Named L P none (eW [u.k, u.p, u.q][i]) := fun u m =>
  ((p.imp (A' := fun u _ => ∀ i : Fin 3, sig.Named L P none (eW [u.k, u.p, u.q][i])) (N := fun e => sig.Named L P none (eW e)) (fun u _ e n a => ⟨(ad_rch n a).2, (ad_rch n a).2⟩) n).mem u m).elim fun _ => id
theorem top_rch {L : Log Rows.In Cell} {r d l P} (p : Pth (Ad L) r d l) (k : ∀ u, Ad L u d → ∀ i : Fin 3, sig.Named L P none (eW [u.k, u.p, u.q][i])) : ∀ u ∈ l, ∀ i : Fin 3, sig.Named L P none (eW [u.k, u.p, u.q][i]) := by
  cases p with | nil a => exact forall_mem_singleton.2 (k _ a) | cons a r => exact forall_mem_append.2 ⟨pth_rch r (k _ a _), forall_mem_singleton.2 (k _ a)⟩
variable {D : Finset (Rows.In × Cell)} (s : Shows D (cf f)) (b : ∀ u ∈ C, Has D (toCu u))
include s b
theorem ac_ad (u d) (a : Ac f C u d) : Ad (· ∈ D) u d := by
  obtain ⟨y, m⟩ := b u a.1.1; have := s _ y m; rw [own0 fun g => congrArg UInt64.toBitVec ((plain_iff.1 a.2).2 g)] at this m; exact ⟨a.2, y, m, a.1.2 ▸ congrArg Rows.Out.lo this⟩
theorem wb_wl (hc : ¬ sig.Col (· ∈ D)) (e) (h : WB (cf f) (ofCu · ∈ C) e) : Wl (· ∈ D) e := by
  obtain ⟨n, m, p, q⟩ := mW.1 (holdsB s (fun u y => (show toCu (ofCu u) = u from rfl) ▸ b _ y) e h); obtain ⟨l, r, t⟩ := wb_pth h (Nat.zero_le _); obtain ⟨v, t⟩ := t 0 (Nat.zero_le _)
  have := top_rch (P := sig.W n.1) (r.mono (ac_ad s b)) (fun u ⟨a, y, o, c⟩ i => by
    rw [Equiv.apply_symm_apply, RecursiveVerifier.WholeMessageStep.dg, q] at c; rw [Sig.uniq hc m o ((if_pos p.2.wf).trans (if_pos (plain_iff.1 a).1).symm) c.symm]; exact .inl (win3 u i)) _ (mem_of_getElem? t)
  exact ⟨n, m, ⟨p, forall_mem_cons.2 ⟨this 1, forall_mem_singleton.2 (this 2)⟩⟩, q⟩
omit s b
open RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren
variable {ρ : CompiledCircuits.Env} (c : ρ.c = cf f) (x o t)
def okL : (hpL x o t).Ok ρ (fun _ u => ofCu u ∈ C) (WB ρ.c (ofCu · ∈ C)) := (hpOk (fun _ h => ⟨rfl, h⟩) t).withKeys _
def treL : Tre (hpL x o t) ρ (fun _ u => ofCu u ∈ C) (WB ρ.c (ofCu · ∈ C)) where
  T := Leaf (Ac f C)
  leaf {e w} h l u := have ⟨_, _, p, _, q⟩ := wb_one (n := w / 8) (c ▸ h) (by omega); ⟨_, p, ext_getElem (by simp [Rn, l]) fun j a _ => by simp at a; simp only [Rn, getElem_map, getElem_range, q j (by omega)]; simp [a]⟩
  up {e r w _ b s} h := fun l ⟨y, p, q⟩ => by
    obtain ⟨z, g, t⟩ := wb_pth (c ▸ h) l; obtain ⟨v, t⟩ := t 0 (Nat.zero_le _); cases z <;> cases t; have n := p.len
    refine ⟨_, by rw [append_assoc, cons_append]; exact g.app (by cases s <;> exact p), q.trans (map_congr_left fun j m => ?_)⟩
    rw [raw_app, getD_append _ _ _ _ (by have := mem_range.1 m; rw [raw_len, n, at8]; simp; omega)]
  nd k u b s h := (wp_nd _ _ k u h).mono fun y ⟨p, q, e, a⟩ => (Al.ms (B := fun _ u => ofCu u ∈ C) (o := o) (fun _ h => ⟨rfl, h⟩) (m := p.l ++ q.l) (show 8 ≤ _ by decide) (top_nd _ p q ▸ a)).imp fun z g => ⟨g.1, g.2.1, by rw [g.2.2.1, D4, ← e]; cases s <;> rfl, by rw [g.2.2.1]; rfl⟩
end ReadStatement
