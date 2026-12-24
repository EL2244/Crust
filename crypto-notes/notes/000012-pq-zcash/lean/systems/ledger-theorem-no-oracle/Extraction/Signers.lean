import Extraction.Hidden
/-! Hidden signers: the hit bound and the assembly. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512
namespace TapeTheorems
open Sys.Proof MainLine AuthData
variable {S : Sys}

/-- As fibre, for a target t z that takes each value at most μ times. -/
theorem fibre' {Z Z' Y : Type} [Fintype Z] [Fintype Z'] [Fintype Y] (f : Z → Y) (t : Z → Z') (g : Z → Z' → ℝ)
    (g0 : ∀ z s, 0 ≤ g z s) {c μ : ℕ} (g1 : ∀ z, ∑ s, g z s ≤ c) (hμ : ∀ s, ∑ z, ind (t z = s) ≤ μ)
    (inv : ∀ z z', f z = f z' → g z = g z') : ∑ z, g z (t z) ≤ c * Fintype.card Y * μ := by
  refine (fibre f (fun z z' => g z (t z')) (fun _ _ => g0 _ _) (c := μ * c) (fun z => ?_)
    fun z z' e => by rw [inv z z' e]).trans_eq (by push_cast; ring)
  refine le_trans (b := ∑ s, μ * g z s) (le_trans (le_of_eq ?_) (sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_right (hμ s) (g0 z s))) ?_
  · simp only [sum_mul]; rw [sum_comm]; simp [ind]
  · rw [← mul_sum, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (g1 z) (Nat.cast_nonneg _)

theorem Tree.Same.map {Qry Ans β γ : Type} [Fintype Ans] (φ : β → γ) {t t' : Tree Qry Ans} {o : t.Run → Option β} {o'}
    (h : Tree.Same t o t' o') : Tree.Same t (fun H => (o H).map φ) t' fun H => (o' H).map φ := by
  induction h with
  | leaf e => exact .leaf (congrArg _ e)
  | coin _ ih => exact .coin ih
  | sample _ _ ih1 ih2 => exact .sample ih1 ih2
  | cut e e' => exact .cut (fun H => by rw [e]; rfl) fun H => by rw [e']; rfl

namespace MainLine
variable (M : MainLine S) (o : M.Run → Option (Finset S.Proof))
noncomputable def vw (s : M.Fork) (b : M.Run) : Option S.Proof :=
  pick (fun _ => True) (M.t.qry s) (if M.On s b then o b else none)
theorem vw_eq (sub : ∀ b, (o b).getD ∅ ⊆ M.Out b) {s b π} (h0 : (M.t.qry s).i = 0) :
    M.vw o s b = some π ↔ M.At s b π ∧ π ∈ (o b).getD ∅ := by
  have e : ∀ π : S.Proof, (π ∈ (if M.On s b then o b else none).getD ∅ ∧ True ∧ π.q 0 = M.t.qry s) ↔
      M.At s b π ∧ π ∈ (o b).getD ∅ := by
    intro π; have := @sub b π; unfold At; rw [h0]; split_ifs with h <;> simp [h]; tauto
  unfold vw
  generalize (if M.On s b then o b else none) = F at e ⊢
  unfold pick; split_ifs with h
  · have h' := (e _).mp h.choose_spec
    exact ⟨fun x => Option.some.inj x ▸ h', fun x => (M.prf_eq.mpr h'.1).symm.trans (M.prf_eq.mpr x.1)⟩
  · simp only [false_iff]; exact fun x => h ⟨π, (e π).mpr x⟩
theorem vw_tape {s} (u : S.Val) (h0 : (M.t.qry s).i = 0) (Gt : M.Run → Prop)
    (hv : ∀ b π, M.vw o s b = some π ↔ M.At s b π ∧ Gt b) (l : List M.Run) :
    opened (M.val s) (M.posAt s) u (l.filter fun b => Gt b) =
      opened (Option.map (·.val 0)) (fun a => a.elim ∅ (·.pos)) u (l.map (M.vw o s)) ∧
    ∀ p, M.table s u p (l.filter fun b => Gt b) = table' u p (l.map (M.vw o s)) := by
  induction l with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons a l ih =>
    by_cases g : Gt a
    · have : M.vw o s a = M.prf s a := Option.ext fun π => by rw [hv, prf_eq]; simp [g]
      simp only [List.filter_cons, g, decide_true, if_true, opened, table, table', List.map_cons, ih.1, ih.2, this]
      simp only [val, posAt, h0, implies_true, and_true]
      congr
    · have : M.vw o s a = none := Option.eq_none_iff_forall_ne_some.mpr fun π h => g ((hv a π).mp h).2
      simp [List.filter_cons, g, opened, table', ih.1, ih.2, this]
theorem guess_forks (n : ℕ) (A : M.Fork → S.Wit → Prop) :
    M.Pr n (fun H tt => ∃ π s, M.On s H ∧ M.vw o s H = some π ∧ A s (guess π ((tt s).map (M.vw o s)))) ≤
    ∑ s, M.reach s * Ψ n (fun _ => True) (A s) (M.t.qry s) fun g =>
      (M.t.fresh S.oracle s).E fun x => g (o (M.t.graft s x.1 x.2)) := by
  let G : M.Fork → M.Run → List M.Run → ℝ := fun s H l =>
    (M.vw o s H).elim 0 fun π => ind (A s (guess π (l.map (M.vw o s))))
  have G0 : ∀ H (tp : M.Tapes), ∀ x ∈ (M.t.log H).map fun e => G e.1 H (tp e.1), 0 ≤ x := by
    intro H tp x hx
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    simp only [G]; cases M.vw o e.1 H; exacts [le_rfl, ind_nonneg _]
  refine (M.Mean_mono n (g := fun H tp => ((M.t.log H).map fun e => G e.1 H (tp e.1)).sum) fun H tp _ =>
    ind_le (List.sum_nonneg (G0 H tp)) ?_).trans (le_of_eq ?_)
  · rintro ⟨π, s, ⟨a, ha⟩, hv, hA⟩
    refine List.single_le_sum (G0 H tp) _ (List.mem_map.mpr ⟨_, ha, ?_⟩)
    simp only [G, hv, Option.elim_some, ind_pos hA]
  · rw [Mean_log]
    refine sum_congr rfl fun s _ => congrArg _ ?_
    have e : ∀ g : Option S.Proof → ℝ, ((M.t.fresh S.oracle s).E fun x =>
        g (pick (fun _ => True) (M.t.qry s) (o (M.t.graft s x.1 x.2)))) =
        (M.t.draw S.oracle s).E fun a => g (M.vw o s a) := by
      intro g
      rw [Tree.draw, Law.E_map]
      exact Law.E_congr _ fun x => by rw [vw, if_pos ⟨_, M.t.mem_log_graft s x.1 x.2⟩]
    simp only [Ψ, e, Ex_map]
    rw [e fun v => v.elim 0 fun π => (M.t.draw S.oracle s).Ex n fun l => ind (A s (guess π (l.map (M.vw o s))))]
    refine Law.E_congr _ fun H => ?_
    simp only [G]; cases M.vw o s H
    exacts [Law.Ex_const _ _ _, rfl]
omit o
theorem table_union {ι : Type} [Fintype ι] (n : ℕ) (A : M.Run → M.Coins n → Prop) (Ev : ι → M.Run → M.Tapes → Prop)
    (h : ∀ H x, A H x → ∃ j ∈ univ, Ev j H (un x.2.2)) : M.Mean3 n (fun H x => ind (A H x)) ≤ ∑ j, M.Pr n (Ev j) :=
  le_trans (Law.E_mono _ fun H => Law.E_mono _ fun x => (ind_mono (h H x)).trans (ind_exists univ _))
    ((M.Mean3_table n fun H tt => ∑ j, ind (Ev j H tt)).trans (Law.E_sum _ _ _)).le
theorem collect {Q : ℕ} (hQ : ∀ H, M.t.nq H ≤ Q) (c : S.Ty → ℝ) {T Wc m : ℝ} {W : S.Ty → ℕ → ℝ} (m0 : 0 ≤ m)
    (hm : ∀ id, ∀ i ≤ (S.iop id).last, S.K id i / 2 ^ S.b id i *
      ((S.iop id).ε i + T / W id i + (if i = 0 then c id / Wc else 0) * T) ≤ m) :
    S.sumKinds (fun id i => S.K id i * (S.iop id).ε i * M.N id i) +
      S.sumKinds (fun id i => T * (1 + S.K id i * M.N id i) / W id i) + T * (2 + ∑ id, S.K id 0 * c id * M.N id 0) / Wc ≤
    Q * m + S.sumKinds (fun id i => T / W id i) + 2 * T / Wc := by
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (M.query_budget Q hQ (fun id i => S.K id i * ((S.iop id).ε i +
    T / W id i + (if i = 0 then c id / Wc else 0) * T)) m m0 fun id i hi =>
      le_trans (le_of_eq (by rw [one_div, inv_pow]; ring)) (hm id i hi)) le_rfl) le_rfl)
  rw [mul_add, add_div, mul_sum, sum_div, ← S.sumKinds_first, add_comm (T * 2 / Wc), ← add_assoc, ← S.sumKinds_add,
    ← S.sumKinds_add, ← S.sumKinds_add, mul_comm T 2]
  congr 2; funext id i
  split_ifs with h0
  · subst h0; ring
  · ring
end MainLine

/-- Every output on an approval is the guess read from the table tape without filter or name test. -/
theorem Hidden.ext_guess {M : MainLine S} (D : Hidden M) {n : ℕ} (o : M.Run → Option (Finset S.Proof)) {H π s a z}
    {x : M.Coins n} (ap : D.Appr π.id) (hs : M.node H π 0 = some s) (h0 : (M.t.qry s).i = 0)
    (ha : D.nm H (un x.1) π = some a) (hv : ∀ b π', M.vw o s b = some π' ↔ M.At s b π' ∧ D.Hid a b)
    (hE : D.ext H x π = .wit z) : guess π ((un x.2.2 s).map (M.vw o s)) = z := by
  have vt := M.vw_tape o (π.val 0) h0 _ hv
  simp only [Hidden.ext, if_pos ap, hs, ha, Option.elim_some, Hidden.extA] at hE
  split_ifs at hE
  all_goals cases hf : (un x.2.1 s).findSome? (D.named s (π.val 0))
  all_goals simp only [hf, Option.elim_some, Option.elim_none, close, reduceCtorEq] at hE
  all_goals split_ifs at hE
  rename_i c2 _ _ _
  have : sInf {j | π.pos ⊆ opened (M.val s) (M.posAt s) (π.val 0) (D.gate a ((un x.2.2 s).take j))} =
      D.tReads s π a (un x.2.2 s) := le_antisymm (Nat.sInf_le c2) (Nat.sInf_le (Or.inl (Nat.sInf_mem
        (s := {j | π.pos ⊆ opened (M.val s) (M.posAt s) (π.val 0) (D.gate a ((un x.2.2 s).take j))}) ⟨_, c2⟩)))
  unfold Hidden.gate at this
  simp only [guess, ← List.map_take, ← fun l => (vt l).1, ← fun l => (vt l).2, this]
  exact Res.wit.inj hE
theorem ind_or6 {p a b c d e f : Prop} (h : p → ((((a ∨ b) ∨ c) ∨ d) ∨ e) ∨ f) :
    ind p ≤ ind a + ind b + ind c + ind d + ind e + ind f := by
  refine (ind_mono h).trans ?_
  iterate 4 refine (ind_or _ _).trans (add_le_add ?_ le_rfl)
  exact ind_or _ _

variable {L : Ledger S.Hash} [Fintype L.Key] [Nonempty L.Key] {U : ℕ} {nx : Keys L U → Tree S.Query S.Ans}
/-- The setting of hidden signers. Of L only the uniform keys and their digests ak are used. kf is the key field of a
name. The secret that a witness holds is sec(key); it takes each value at most mult times (sec = id and mult = 1 for
uniform keys). -/
structure Signers (G : Game S (keyTree nx)) extends Hidden G.line where
  Rev : (keyTree nx).Run → Fin U → Prop
  kf : S.Str → S.Hash
  Sec : Type
  [finSec : Fintype Sec]
  key : S.Wit → Sec
  sec : L.Key → Sec
  mult : ℕ
  mult_le : ∀ s, ∑ z, ind (sec z = s) ≤ mult
  nS : ℕ
  hid : ∀ a H, Hid a H ↔ ∃ j, kf a = ak H j ∧ ¬ Rev H j
  inj : ∀ H, ∀ π ∈ G.line.Out H, Function.Injective (ak H)
  few : ∀ H, #{π ∈ G.line.Out H | Appr π.id} ≤ nS
  blind : ∀ j i i', (∀ j' ≠ j, keyAt i j' = keyAt i' j') → L.h (.c1 (keyAt i j)) = L.h (.c1 (keyAt i' j)) →
    Tree.Same (nx (keyAt i)) (fun H => if Rev ⟨i, H⟩ j then none else some (G.line.Out ⟨i, H⟩))
      (nx (keyAt i')) fun H => if Rev ⟨i', H⟩ j then none else some (G.line.Out ⟨i', H⟩)

attribute [instance] Signers.finSec
namespace Signers
variable {G : Game S (keyTree nx)} (D : Signers G) {n : ℕ}
noncomputable def wits (H : G.line.Run) (x : G.line.Coins n) (π : S.Proof) : Option S.Wit :=
  if π ∈ G.line.Out H then (match D.ext H x π with | .wit w => some w | _ => none) else none
/-- The extractor followed by Brk. -/
noncomputable def extBrk (b : Break S G.line.Run) (H : G.line.Run) (x : G.line.Coins n) : b.Sol :=
  if h : ∃ z, Coll S.h z ∧ ∃ π ∈ G.line.Out H, D.ext H x π = .coll z then b.emb h.choose else b.brk H (D.wits H x)
/-- Some named approval has a witness that holds the named key. -/
def Hit (H : G.line.Run) (w : S.Proof → Option S.Wit) : Prop :=
  ∃ π ∈ G.line.Out H, D.Appr π.id ∧ ∃ a j z, (w (D.tie H π)).bind (D.name H π) = some a ∧ D.kf a = ak H j ∧
    w π = some z ∧ D.key z = D.sec (sk H j)
/-- Witnesses of the spends and of the approvals they name give a solution or a hit. -/
def Witnessed (b : Break S G.line.Run) (Win Short : G.line.Run → Prop) : Prop :=
  (∀ H, Win H → G.Acc H) ∧ ∀ H, G.Open H → Win H → ¬ Short H → ∀ w : S.Proof → Option S.Wit,
    (∀ π ∈ G.line.Out H, (D.Appr π.id → (w (D.tie H π)).bind (D.name H π) ≠ none) → ∃ z, w π = some z ∧ π.Witness z) →
    b.Solved (b.brk H w) ∨ D.Hit H w

theorem nm_eq {H π} (x : G.line.Coins n) (hπ : π ∈ G.line.Out H) (ap : D.Appr π.id) :
    (D.wits H x (D.tie H π)).bind (D.name H π) = D.nm H (un x.1) π := by
  simp only [wits, Hidden.nm, MainLine.wits, Hidden.ext, if_neg (D.tie_mem H π hπ ap).2]
  rfl

/-- ξ ≤ n_S U mult 2^(σ - |sk|). -/
theorem hit_bound [Fintype S.Hash] (n : ℕ) : G.line.Mean3 n (fun H x => ind (D.Hit H (D.wits H x))) ≤
    U * (D.nS * Fintype.card S.Hash * D.mult / Fintype.card L.Key) := by
  let o : Fin U → (keyTree nx).Run → Option (Finset S.Proof) := fun j H =>
    (if D.Rev H j then none else some (G.line.Out H)).map (filter fun π => D.Appr π.id)
  have mem : ∀ j H π, π ∈ (o j H).getD ∅ ↔ π ∈ G.line.Out H ∧ D.Appr π.id ∧ ¬ D.Rev H j := fun j H π => by
    simp only [o]; split_ifs with h <;> simp [h]
  have coin : ∀ (s : G.line.Fork) (H : G.line.Run), G.line.On s H → s.1 = H.1 := by
    rintro s ⟨i, H⟩ ⟨a, ha⟩
    obtain ⟨e, -, h⟩ := List.mem_map.mp ha
    exact (congrArg (fun x => x.1.1) h).symm
  let Ev := fun j H (tt : G.line.Tapes) => ∃ π s, G.line.On s H ∧ G.line.vw (o j) s H = some π ∧
    D.key (guess π ((tt s).map (G.line.vw (o j) s))) = D.sec (keyAt s.1 j)
  have step : ∀ H (x : G.line.Coins n), D.Hit H (D.wits H x) → ∃ j ∈ univ, Ev j H (un x.2.2) := by
    rintro H x ⟨π, hπ, ap, a, j, z, ha, hj, hz, hk⟩
    rw [D.nm_eq x hπ ap] at ha
    obtain ⟨s, hs, -⟩ := G.line.node_spec hπ 0 (Nat.zero_le _)
    obtain ⟨hat, h0⟩ := G.line.at_of_node hπ (Nat.zero_le _) hs
    have hv : ∀ b π', G.line.vw (o j) s b = some π' ↔ G.line.At s b π' ∧ D.Hid a b := fun b π' => by
      refine (G.line.vw_eq _ (fun b π h => ((mem j b π).mp h).1) h0).trans
        (and_congr_right fun h => (mem j b π').trans (Iff.trans ?_ (D.hid a b).symm))
      have e : ak H j = ak b j := congrArg (fun i => L.h (.c1 (keyAt i j))) ((coin s H hat.1).symm.trans (coin s b h.1))
      exact ⟨fun r => ⟨j, hj.trans e, r.2.2⟩, fun ⟨j', e', r⟩ => ⟨h.2.1, by rw [← h.id, hat.id]; exact ap,
        D.inj b π' h.2.1 (e'.symm.trans (hj.trans e)) ▸ r⟩⟩
    have hE : D.ext H x π = .wit z := by
      rw [wits, if_pos hπ] at hz
      generalize D.ext H x π = r at hz
      cases r <;> cases hz
      rfl
    refine ⟨j, mem_univ _, π, s, hat.1, (hv H π).mpr ⟨hat, (D.nm_ok ha).2⟩, ?_⟩
    exact (congrArg D.key (D.ext_guess (o j) ap hs h0 ha hv hE)).trans
      (hk.trans (congrArg (fun i => D.sec (keyAt i j)) (coin s H hat.1).symm))
  refine (G.line.table_union n _ Ev step).trans ((sum_le_sum
    (g := fun _ => (D.nS * Fintype.card S.Hash * D.mult / Fintype.card L.Key : ℝ)) fun j _ => ?_).trans (by simp))
  let Φ := fun (i : Fin (Fintype.card (Keys L U))) (z : D.Sec) => (nx (keyAt i)).forkSum S.oracle
    (Ψ n (fun _ => True) fun w => D.key w = z) fun H => o j ⟨i, H⟩
  have tot : ∀ i, (∀ z, 0 ≤ Φ i z) ∧ ∑ z, Φ i z ≤ D.nS := fun i => by
    refine forkSum_total n _ D.key _ (fun H => ?_) _ fun H => ?_
    · have := G.fresh ⟨i, H⟩
      simp only [Tree.qlog, Tree.log, List.map_map] at this ⊢
      exact this
    · simp only [ind_pos trivial, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
      exact (card_le_card fun π h => mem_filter.mpr ⟨((mem _ _ _).mp h).1, ((mem _ _ _).mp h).2.1⟩).trans (D.few ⟨i, H⟩)
  refine (G.line.guess_forks (o j) n fun s w => D.key w = D.sec (keyAt s.1 j)).trans ((Tree.fsum_coin _).trans_le
    (le_trans (le_of_eq ?_) (mean_keys (fun k => Φ (Fintype.equivFin _ k) (D.sec (k j))) j _ fun k => ?_)))
  · refine sum_congr rfl fun i _ => ?_
    simp only [keyAt, Equiv.apply_symm_apply, Φ, Tree.forkSum, mul_sum, ← mul_assoc]
    rfl
  · simp only [Function.update_self]
    exact fibre' (fun z => L.h (.c1 z)) D.sec (fun z => Φ (Fintype.equivFin _ (Function.update k j z)))
      (fun _ => (tot _).1) (fun _ => (tot _).2) D.mult_le fun z z' e => funext fun y => ((D.blind j _ _ (fun j' hj => by
        simp [keyAt, Function.update_of_ne hj]) (by simpa [keyAt] using e)).map _).forks S.oracle _ (Ψ_none n _ _)

/-- W is a work factor in the limit of long cuts: limsup of the success ≤ (any bound on the mean times) / W. -/
def _root_.TapeTheorems.LimitWork (W : ℝ) (succ time : ℕ → ℝ) : Prop :=
  ∀ θ, (∀ n, time n ≤ θ) → ∀ η > 0, ∀ᶠ n in Filter.atTop, succ n ≤ θ / W + η

/-- The hidden-signer lemma. Δ is 0, or a bound on Σ δ_i that replaces the terms in W_i. -/
theorem hidden_lemma [Fintype S.Hash] (b : Break S G.line.Run) (Win Short : G.line.Run → Prop)
    (hw : D.Witnessed b Win Short) {Q : ℕ} {κ T Wc m Δ : ℝ} {W : S.Ty → ℕ → ℝ} (hQ : ∀ H, (keyTree nx).nq H ≤ Q)
    (hκ : G.line.law.P (fun H => G.Acc H ∧ ¬ G.Reader H) ≤ κ) (T0 : 0 ≤ T) (K1 : ∀ id, 1 ≤ S.K id 0) (m0 : 0 ≤ m)
    (hm : ∀ id, ∀ i ≤ (S.iop id).last, S.K id i / 2 ^ S.b id i *
      ((S.iop id).ε i + T / W id i + (if i = 0 then D.factor id / Wc else 0) * T) ≤ m)
    (hδ : ∀ n, S.sumKinds (fun id i => G.line.Pr n (G.line.FWin id i)) ≤
      S.sumKinds (fun id i => T * (1 + S.K id i * G.line.N id i) / W id i) + Δ)
    (hWc : LimitWork Wc (fun n => G.line.Mean3 n fun H x => ind (b.Solved (D.extBrk b H x)))
      fun n => T * (2 + G.line.Mean3 n fun H x => D.time H x)) :
    G.line.law.P Win ≤ κ + Q / Fintype.card S.Link + G.line.law.P Short +
      U * (D.nS * Fintype.card S.Hash * D.mult / Fintype.card L.Key) + Q * m + S.sumKinds (fun id i => T / W id i) +
      2 * T / Wc + Δ := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt ((S.sumKinds (fun id i => S.K id i * G.line.N id i) +
    ∑ id, S.K id 0 * D.factor id * G.line.N id 0) / (η / 2))
  obtain ⟨n, e2, hn⟩ := ((hWc _ (fun n => mul_le_mul_of_nonneg_left (add_le_add le_rfl (D.cost n K1)) T0) _
    (half_pos hη)).and (Filter.eventually_gt_atTop k)).exists
  have kn : (k : ℝ) < n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := (Nat.cast_nonneg k).trans_lt kn
  have e1 := (D.error n K1 (by omega)).trans (add_le_add (add_le_add le_rfl (hδ _)) (show _ ≤ η / 2 by
    rw [div_le_iff₀ n0]; rw [div_lt_iff₀ (half_pos hη)] at hk; nlinarith))
  have e3 := G.line.collect hQ D.factor m0 hm
  have e4 : G.line.law.P (fun H => ¬ Ordered (keyTree nx) H) ≤ _ := order_lemma _ G.fresh Q hQ
  have e5 := D.hit_bound n
  have e6 : G.line.law.P Win ≤ G.line.Mean3 n fun H x => ind (G.Acc H ∧ ¬ G.Reader H) +
      ind (¬ Ordered (keyTree nx) H) + ind (Short H) + ind (D.Hit H (D.wits H x)) + ind (¬ D.Ok H x) +
      ind (b.Solved (D.extBrk b H x)) := by
    refine Law.E_mono _ fun H => (Law.E_const _ _).symm.trans_le (Law.E_mono _ fun x => ?_)
    refine ind_or6 fun win => ?_
    by_contra hc
    simp only [not_or, not_and, not_not] at hc
    obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
    unfold extBrk at c6
    split_ifs at c6 with h
    · exact c6 (b.emb_ok _ h.choose_spec.1)
    · refine (hw.2 H ⟨c1 (hw.1 H win), c2⟩ win c3 _ fun π hπ hn => ?_).elim c6 c4
      obtain ⟨w, h1, h2⟩ := (c5.resolve_left fun ⟨π, hπ, x, h1, h2⟩ => h ⟨x, h2, π, hπ, h1⟩) π hπ
        fun ap => D.nm_eq x hπ ap ▸ hn ap
      exact ⟨w, by simp only [wits, if_pos hπ, h1], h2⟩
  simp only [Mean3, Law.E_add, Law.E_const] at e1 e2 e5 e6
  unfold Law.P at *
  linarith
end Signers
end TapeTheorems
