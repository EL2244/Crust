import StatelessSigner.WordSigner
import LedgerRules.SigBytesSound
import LedgerRules.FewUnitsBytes
/-! The join of theftQuad, met_verify and the forgery game.
The hypotheses are that all facts are backed and that every port has a satisfied row. -/
namespace HashSigs.WordVerifier
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam
def dg (x : W4) : Leaf.Dg := ⟨x.a.toBitVec, x.b.toBitVec, x.c.toBitVec, x.d.toBitVec⟩
theorem dg_inj {x y : W4} (h : dg x = dg y) : x = y := by
  cases x; cases y; simp only [dg, Leaf.D.mk.injEq, UInt64.toBitVec_inj] at h; simp [h]
/-- Some witness of the list satisfies the signature row for (key, message). -/
def Row (c : CompiledCircuits.Cf) (id : Leaf.Dg) (ws : List (Leaf.Dg × (ℕ → TowerField.K))) (s : W4 × W4) : Prop :=
  ∃ σ, (dg s.2, σ) ∈ ws ∧ (ChainSigSet.stm (set id)).Met c ((dg s.1).l ++ (dg s.2).l) σ
theorem join {net chid pk Kp P a} {v : ℕ → Dial} (k : DialOk P v) {c id path ws} {X : List (Ub W4)}
    (tr : AllTrue (famQ net chid pk Kp a k) (Row c id ws) X) {B : List (Call W4)} (hB : Tg B) {hon : Hon W4}
    (ho : hon.Ok a (famQ net chid pk Kp a k)) {J t t' as} {y : Body W4 × ℕ × W4}
    (b : BodyOk (opsQuadK net chid pk Kp) ((famQ net chid pk Kp a k).at' t) ((v 0).h P) as t' y)
    {x g} (mx : x ∈ hon.notes) (mg : g ∈ y.1.pairs) (e : x.1.hit (opsQuadK net chid pk Kp) P ((v 0).h P) J g = true)
    {U α : Type} (sd : U → Leaf.Dg) (θ : List (Qry U × α)) (own : ℕ → Option U)
    (hp : ∀ i u, own i = some u → asked θ (.pub u))
    (hk : ∀ i u q, own i = some u → x.2.ks[i]? = some q → dg q.1 = ChainSigSet.keyOf c (set id) (sd u) path) :
    let o := opsQuadK net chid pk Kp
    let F := famQ net chid pk Kp a k
    let C := hdC o y.1.toHd ++ (B ++ hon.calls a F J)
    -- Sign is asked only in a recorded run of that key
    (∀ u s m, ¬ asked θ (.corrupt u) → asked θ (.sign u s (dg m)) → ∃ r ∈ hon.runs,
      dg r.1.2 = ChainSigSet.keyOf c (set id) (sd u) path ∧ r.2.2.tau = none ∧ r.2.2.msg o P = m) →
    -- fewer than max(1, thr) seats are corrupt or approved a display of this bundle and note
    Set.ncard {i | ∃ q, x.2.ks[i]? = some q ∧ ((∀ u, own i = some u → asked θ (.corrupt u)) ∨
      ∃ w, ∃ r ∈ hon.runs, r.1.2 = q.1 ∧ r.2.1 = x.1.1.au ∧ Agree o P y.1 r.2.2 ∧
        { x.1.2 with v := w } ∈ r.2.2.acts true)} < max 1 x.2.t.toNat →
    (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → ∀ f ∈ y.1.facts o (F.at' t) y.2.2, Backed F X t f) →
    OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F) (∃ u, ∃ z ∈ ws, asked θ (.pub u) ∧
      ChainSigSet.verify c (set id) (ChainSigSet.keyOf c (set id) (sd u) path) z.1 (ChainSigSet.sigOf (set id) c z.2) = true ∧
      ¬ asked θ (.corrupt u) ∧ ∀ s, ¬ asked θ (.sign u s z.1)) := by
  intro o F C hr few bk
  refine (theftQuad k tr hB ho b mx mg e bk).imp ?_
  rintro ⟨w, lo, hi, s, s1, s2, s3, s4⟩
  by_contra no
  refine absurd few (not_lt.2 (le_trans (max_le (List.length_pos_iff.2 s2) s3) ?_))
  rw [← List.toFinset_card_of_nodup s1, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun i hi => ?_) ((Set.finite_lt_nat x.2.ks.length).subset
    fun i ⟨q, h, _⟩ => (List.getElem?_eq_some_iff.1 h).1)
  obtain ⟨q, q1, ⟨σ, m1, m2⟩, q2 | q2⟩ := s4 i (by simpa using hi)
  · exact ⟨q, q1, .inr ⟨w, q2⟩⟩
  refine ⟨q, q1, .inl fun u hu => ?_⟩
  by_contra nc
  refine no ⟨u, _, m1, hp i u hu, hk i u q hu q1 ▸ ChainSigSet.met_verify _ (show 71 < 2 ^ 64 by decide) m2, nc, fun s h => ?_⟩
  obtain ⟨r, r1, r2, r3, r4⟩ := hr u s _ nc h
  exact q2 r r1 (dg_inj (r2.trans (hk i u q hu q1).symm)) r3 r4
open Classical in
/-- The forger that tries the extracted rows in turn wins whenever the join gives a forgery. -/
noncomputable def tryRows (c : CompiledCircuits.Cf) (id : Leaf.Dg) {U C : Type} [Fintype U] (A : Forger U C)
    (rows : C → List (Qry U × Ans) → List (Leaf.Dg × (ℕ → TowerField.K))) : Forger U C :=
  { A with out := fun x θ => (((Finset.univ.toList.product (rows x θ)).map fun z =>
      (z.1, z.2.1, ChainSigSet.sigOf (set id) c z.2.2)).find? fun f => decide ((∃ vk p, (.pub f.1, .key vk p) ∈ θ ∧
        ChainSigSet.verify c (set id) vk f.2.1 f.2.2 = true) ∧ ¬ asked θ (.corrupt f.1) ∧
        ∀ s, ¬ asked θ (.sign f.1 s f.2.1))).getD (A.out x θ) }
theorem mem_run' {Q A : Type} (adv : List (Q × A) → Q) (f : Q → A) (n) {e} (h : e ∈ HashSigs.run adv (fun _ => f) n) :
    e.2 = f e.1 := by
  induction n with
  | zero => cases h
  | succ n ih => rcases List.mem_cons.1 h with rfl | h; exacts [rfl, ih h]
open Classical in
theorem tryRows_wins (c id path) {U C : Type} [Fintype U] (A : Forger U C) (rows) (x : C × (U → Leaf.Dg)) :
    let θ := HashSigs.run (A.adv x.1) (fun _ => game c id path x.2) A.n
    (∃ u, ∃ z ∈ rows x.1 θ, asked θ (.pub u) ∧
      ChainSigSet.verify c (set id) (ChainSigSet.keyOf c (set id) (x.2 u) path) z.1 (ChainSigSet.sigOf (set id) c z.2) = true ∧
      ¬ asked θ (.corrupt u) ∧ ∀ s, ¬ asked θ (.sign u s z.1)) → Wins c id path (tryRows c id A rows) x := by
  rintro θ ⟨u, z, hz, ⟨a, ha⟩, h⟩
  obtain rfl : a = game c id path x.2 (.pub u) := mem_run' _ _ _ ha
  simp only [Wins, tryRows]
  generalize hf : List.find? _ _ = f
  cases f with
  | none =>
    refine absurd ?_ (List.find?_eq_none.1 hf (u, z.1, _)
      (List.mem_map.2 ⟨(u, z), List.pair_mem_product.2 ⟨by simp, hz⟩, rfl⟩))
    rw [decide_eq_true_eq]; exact ⟨⟨_, _, ha, h.1⟩, h.2⟩
  | some f =>
    have := List.find?_some hf
    rw [decide_eq_true_eq] at this
    obtain ⟨⟨vk, p, g1, g2⟩, g3⟩ := this
    cases mem_run' _ _ _ g1
    exact ⟨g2, g3⟩
end HashSigs.WordVerifier
