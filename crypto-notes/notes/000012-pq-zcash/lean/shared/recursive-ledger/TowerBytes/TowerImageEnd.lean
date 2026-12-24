import TowerBytes.TowerImageTest
/-! The tower from bytes: what the test and the checks of leaf, node and block give; the end theorem. -/
set_option maxRecDepth 20000
namespace TowerProofs.ByteImages.MergeTowerImage.Im
open SlotProgramsModel SliceQuantum ReferenceVerifier BlakeCipher BlakeCompression Leaf LedgerRules.Chain
open Rows (D In Out)
variable (I : Im) {σ τ ρ : Type} (a : Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ)
/-- t is the tower that the image holds, and the checks on bytes are its checks -/
structure Sound (t : TU) : Prop where
  ok : t.OkW
  par : t.R + 1 = I.r ∧ t.nL = 2 ∧ (∀ j < 2, t.lf j = (I.lf f j).norm) ∧ (t.u.hI, t.u.hS, t.u.hA, t.u.spd) = (I.cv 0, I.cv 1, I.cv 2, hw I.s 4)
  leaf : ∀ j < 2, ∀ b B, (I.leaf j b).Runs (KeccakPrograms.ByteWires.onL B) true → ∃ ln, (t.lf j).Row B (itemB b) ln
  node : ∀ k N p B, (I.node k N p).Runs B true → ∃ x, t.node x ∧ t.lvl x + 1 = k ∧ t.PassN x B (two N)
  wrap : ∀ L p B, (I.wrap L p).Runs B true → ∃ y : t.St, L ⊆ y.2 ∧ (y.2.length ≤ 1024 ∧ y.2 ⊆ L) ∧ t.PassW B y
theorem tv_eq (t : Nt) : I.tv = Nt.tv { t with T := fun i => I.T.getD (i - 11) ListProofImage.e0 } := by
  funext i v
  have := GSeal.ImagePinning.W.φ_tw { t with T := fun i => I.T.getD (i - 11) ListProofImage.e0 } i (v.map (List.map GSeal.ImagePinning.W.ψ))
  simp only [List.map_map, Function.comp_def, GSeal.ImagePinning.W.φψ, List.map_id'] at this
  rw [← this, tv, I.hW]; congr 2; funext j
  simp only [Array.getElem?_map, Array.getD_eq_getD_getElem?]; cases I.T[j - 11]? <;> rfl
variable {I a f aL}
attribute [local irreducible] okN pg renOk hash fds lfOf TU.parts TL.parts rngs fmt cv KeccakPrograms.ByteWires.parse vk0 in
theorem ok_all {pin} (o : I.ok a f aL pin = true) : hash I.m = pin ∧ ∃ t, I.Sound f t := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at o; obtain ⟨⟨⟨o0, hd⟩, -⟩, o⟩ := o; split at o; swap; cases o
  next h =>
  simp only [parts, tasks_iff, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_finRange, true_implies] at o
  obtain ⟨⟨o4, o5⟩, o1, o2⟩ := o
  have hd : hw I.m 15 = 2 ∧ 0 < I.r := by simp only [hdOk, Bool.and_eq_true, decide_eq_true_eq] at hd; omega
  generalize e : I.tl a f I.fds h = l at *; generalize mks a l = M at *
  have t := TU.parts_ok (TL.ok_of o1) o2
  have n : l.n = I.n := by rw [← e]; rfl
  have bat : ∀ x, (I.tu a l M).norm.bat x = decide (x.1 = 0) := by subst e; exact fun _ => rfl
  have lf : ∀ j < 2, (I.tu a l M).norm.lf j = (I.lf f j).norm := by subst e; exact fun | 0, _ | 1, _ => rfl
  have v : I.tv = (I.tu a l M).norm.tv := by
    rw [I.tv_eq l.toNt]; subst e; funext i y; rw [Nt.tv, Nt.tab, Nt.tv, Nt.tab]; split; rfl
    show tabO (I.T.getD (i - 11) ListProofImage.e0) _ = tabO { (I.T.mapIdx fun i => ren a.VT (a.ν i)).getD (i - 11) ListProofImage.e0 with view := a.VT } _
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
    cases e : I.T[i - 11]? with
    | none => simp [tabO, tabP, ListProofImage.e0]
    | some P => exact (tab_ren _ _ _ (Array.all_eq_true_iff_forall_mem.1 o4 (P, _) (Array.mem_zipIdx_iff_getElem?.2 e)) _).symm
  have run : ∀ k S p B, (I.run k S p).Runs B true → 0 < k → ∃ x : Fin ((I.tu a l M).norm.n + 1), x.1 = k ∧ ¬ (I.tu a l M).norm.bat x ∧ (((I.tu a l M).norm.f x).gg = I.gg x ∧
      (I.r < x → (I.tu a l M).norm.rk ((I.tu a l M).norm.ch x) = r32 (I.rc I.r) 0)) ∧ (S.length = 2 * 2 ^ I.gg k → (I.tu a l M).norm.PassN x B S) := fun k S p B r k0 => by
    unfold Im.run at r; split at r; swap; cases r
    next R q =>
    have := (Array.getElem?_eq_some_iff.1 q).1
    obtain ⟨x, rfl⟩ : ∃ x : Fin ((I.tu a l M).norm.n + 1), x.1 = k := ⟨⟨k, by show k < l.n + 1; unfold Im.n at n; omega⟩, rfl⟩
    have b : ¬ (I.tu a l M).norm.bat x := by rw [bat]; exact fun c => k0.ne' (of_decide_eq_true c)
    have o := o5 x; simp only [lastOk, q, Option.all_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at o
    obtain ⟨o, w⟩ := o.resolve_left (by omega); have m := (t.1.2.2.1 x b).num
    have g : (I.tu a l M).norm.OkV x := (Classical.em _).elim (t.2 x b) fun c => t.1.2.2.2 x (by simp [TU.node, b, c])
    exact ⟨x, rfl, b, o, fun s => ⟨b, _, node_acc (x := 0) (g.regd m) rfl w (by rw [s, ← o.1]; exact m.1.2.2.2.2.symm) (v ▸ r)⟩⟩
  refine ⟨o0, _, t, ⟨by show I.r - 1 + 1 = _; omega, by subst e; show hw I.m 15 / 2 % 2 + 1 = 2; omega, lf, rfl⟩, fun j u b B => row_of (by rw [lf j u]; unfold Im.lf lfOf; rfl), fun k N p B r => ?_, fun L p B r => ?_⟩
  · unfold Im.node at r; split at r; swap; cases r
    obtain ⟨x, rfl, b, g, w⟩ := run _ _ _ _ r (by omega)
    have c : ¬ (I.tu a l M).norm.top x := by show ¬ decide (I.r < x.1) = true; simp; omega
    have := ((if_neg c).mp ((t.1.2.2.1 x b).good ((I.tu a l M).norm.tb ((I.tu a l M).norm.f x)))).1.num.1
    exact ⟨x, by simp [TU.node, b, c], by show x.1 - 1 + 1 = _; omega, w (by rw [← g.1, this]; rfl)⟩
  · unfold Im.wrap at r; split at r; swap; cases r
    next k q =>
    split at r; cases r
    have m := List.mem_range'_1.1 (List.mem_of_find?_eq_some q); have q : L.length ≤ 2 ^ I.gg k := by simpa using List.find?_some q
    obtain ⟨x, rfl, b, g, w⟩ := run _ _ _ _ r (by omega)
    have s : (I.pad x L).length = 2 ^ I.gg x := by simp [pad]; omega
    have : I.stmW x L = (I.tu a l M).norm.stm (x, I.pad x L) := by
      rw [TU.stm, g.1, g.2 (by omega), ← s, stmW, wds, List.flatMap_map]; generalize I.pad x L = P
      conv => lhs; rw [show P = (List.range P.length).map (P.getD · (0, 0)) from List.ext_getElem (by simp) fun i u _ => by simp [u], List.flatMap_map]
      rfl
    exact ⟨(x, I.pad x L), List.subset_append_left .., ⟨s ▸ Nat.pow_le_pow_right two_pos (Nat.min_le_right _ 10), List.append_subset.2 ⟨.refl _, fun _ u => by cases L; contradiction; exact List.eq_of_mem_replicate u ▸ .head _⟩⟩, by show decide (I.r < x.1) = true; simp; omega, s.trans (by rw [g.1]),
      this ▸ w (by rw [this, TU.stm, wds_len, List.length_map, List.length_range, g.1])⟩
/-- all that is read comes from the pinned bytes -/
theorem image {m pin} (o : (opn m).ok a f aL pin = true) : hash m = pin ∧ ∃ t, (opn m).Sound f t := ok_all o
theorem stamp_wrap {x R p B} (l : I.r < x) (h : (I.stamp x R p).Runs B true) : (I.wrap (R.map fun y => I.stm y.1 y.2) p).Runs B true := by
  unfold stamp at h; dsimp only at h; split at h; exacts [h, nomatch h]
/-- one hash that the validator computes is a true call; stm_real chains these into the statement -/
theorem hsh_real (h a b) : Hsh Nt.RealB h a b (hsh h a b) := ⟨Rows.E _, rfl, rfl⟩
theorem stm_real (an l) : ∃ c, Ch (0, 0) (Hsh Nt.RealB (I.cv 0)) l c ∧ Hsh Nt.RealB (I.cv 0) c an (I.stm an l) :=
  ⟨_, by induction l with | nil => exact .nil | cons _ _ i => exact .cons i (hsh_real ..), hsh_real ..⟩
/-- The end theorem on bytes. E = stamps (statements, proof). Each statement of a stamp that the check accepts on the log D is a tree of merges over bases whose cells have decoded witnesses, on the true calls of the decoded clients; TU.ladder bounds each Down. -/
theorem Sound.fin {t} (s : I.Sound f t) {D} (d : t.DownW D) (E : List (List (Q × Q) × ByteArray)) : ∃ V, (V.length ≤ 1024 * E.length ∧ ∀ m ∈ V, t.DecW D m ∧ ∃ e ∈ E, m.2.2 ∈ e.1) ∧ t.Walk t.R V fun V0 A => TU.Floor s.ok.1 V0 fun W =>
    ∀ e ∈ E, (I.wrap e.1 e.2).Runs (prim t.π (· ∈ D)) true → ∀ N ∈ e.1, t.Tree (t.Cs A) (fun y => ∃ w, (y.1, w) ∈ W ∧ (t.lf y.1).Cell y.2 w) t.R N := by
  obtain ⟨U, a, b, c⟩ := TShort.pool (A := fun e => e ∈ E ∧ (I.wrap e.1 e.2).Runs (prim t.π (· ∈ D)) true) (P := fun y : t.St => y.2.length ≤ 1024 ∧ ∃ e ∈ E, y.2 ⊆ e.1)
    (R := fun e l => ∃ y ∈ l, e.1 ⊆ y.2 ∧ t.PassW (prim t.π (· ∈ D)) y) (fun _ => 1) (fun e r => have ⟨y, u, v, w⟩ := s.wrap _ _ _ r.2; ⟨[y], le_rfl, List.forall_mem_singleton.2 ⟨v.1, e, r.1, v.2⟩, fun _ k => ⟨y, k (.head _), u, w⟩⟩) E
  exact (TU.tower s.ok.1 d U).imp fun V k => ⟨⟨k.1.1.trans ((List.sum_le_card_nsmul _ 1024 (List.forall_mem_map.2 fun y u => (b y u).1)).trans (by simp at a ⊢; omega)),
    fun m u => (k.1.2 m u).imp_right fun ⟨y, v, w⟩ => (b y v).2.imp fun _ z => ⟨z.1, z.2 w⟩⟩, k.2.mono fun _ _ k => k.mono fun _ k e m r N u => have ⟨y, x, v, w⟩ := c _ (List.Subset.refl _) e m ⟨m, r⟩; k y x w N (v u)⟩
#print axioms ok_all
#print axioms Sound.fin
end TowerProofs.ByteImages.MergeTowerImage.Im
