import TowerBytes.MaskedSealEnd
import TowerBytes.QuantumFunctionSteps
/-! One attacker, in the form of FinYGraded: A asks G, Keccak-f and any other function h. Each level is charged all calls or more. The two steps against quantum callers. -/
open Classical
theorem TowerProofs.P3.logs2 {A B C D E F β γ : Type} (I : TowerProofs.Ideal A B) (J : TowerProofs.Ideal C D) (g k) (h : E → F) (p : TowerProofs.P3 A B C D E F β) (r : β → TowerProofs.OP A B γ) (s : β → Finset B → TowerProofs.OP C D γ) :
    let x := (p.p1 (J.ans k) h).run (I.ans g); let u := I.log g ((p.p1 (J.ans k) h).bind r) ∅
    (∃ o, I.log g (r x) o = u) ∧ ∃ o, J.log k (s x u) o = J.log k ((p.p2 (I.ans g) h ∅).bind fun z => s z.1 (I.log g (r z.1) z.2)) ∅ := by
  simp only [TowerProofs.Ideal.log_bind, run2]; exact ⟨⟨_, rfl⟩, _, rfl⟩
namespace TowerProofs.ByteImages.FTwoLanes.OneAttacker
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum GSeal.ImagePinning Leaf Bt Nt TLanes TL Im
variable {τ ρ Ω E F : Type} [Fintype Ω] {adv : ByteArray → (ℕ → AdF) × Crt} (i : (famX τ ρ adv).ι) (ptr : ReferenceVerifier.Tm → ℕ) (pa : Array Q → ℕ) (X : TShort.LgShort → Ob → ℕ → ℕ → TowerField.K)
noncomputable abbrev wK := FamilyFormats.ideal ((famX τ ρ adv).t i).κ2 ((famX τ ρ adv).t i).hK
/-- g = lane tables decoded from D behind the seal e -/
def Got (D : TShort.LgShort) (e : Ob) (g : ℕ → ℕ → TowerField.K) : Prop := ∃ (x : ((famX τ ρ adv).t i).St) (W : _), (x.i.1, x.nt, x.L, x.ep) = (e.1, e.2.1, e.2.2.1, GSeal.ImagePinning.d32 e.2.2.2 0) ∧ (famX τ ρ adv).Dec D ⟨i, x⟩ g W ∧ ((famX τ ρ adv).t i).FitX x.n x.L g
def Finds : Prop := ∀ D e g, Got i D e g → Got i D e (X D e)
theorem finds : Finds i fun D e => epsilon (Got i D e) := fun _ _ g u => epsilon_spec ⟨g, u⟩
/-! the validators of the two games -/
def vG (x : Blk) := OP.seq (x.2.map fun e => GSeal.up (chkX i.1 ptr pa e))
noncomputable def vK (x : Blk) (u : TShort.LgShort) := OP.seq ((x.1.map (fun b => lk (leafSeal (opn i.1).kx b)) ++ x.2.flatMap fun e : Ob => (List.range e.2.2.1.length).flatMap fun J =>
  (List.range (((famX τ ρ adv).t i).lf (J % 2)).KP.ncall).map fun c => OP.ask (Sum.inl (KeccakPrograms.gate (X u e J) c).1) fun _ => .ret true).map (liftK ((famX τ ρ adv).t i).κ2))
variable (g : GSeal.ideal.Ω) (k : (wK i).Ω) (h : E → F) (A : P3 Rows.In (Rows.In × GSeal.Cell) (FamilyFormats.St ⊕ FamilyFormats.St) (FamilyFormats.St × FamilyFormats.Cell ((famX τ ρ adv).t i).κ2) E F Blk)
noncomputable def aG := (A.p1 ((wK i).ans k) h).bind (vG i ptr pa)
noncomputable def aK := (A.p2 (GSeal.ideal.ans g) h ∅).bind fun z => vK i X z.1 (GSeal.ideal.log g (vG i ptr pa z.1) z.2)
/-- leaves and seals pass under the real hashes, and a listed word has no witness decoded from the calls of Keccak-f -/
def Wins : Prop := let x := (A.p1 ((wK i).ans k) h).run (GSeal.ideal.ans g); let D := (wK i).log k (aK i ptr pa X g h A) ∅; let I := opn i.1
  (I.blockX I.kx (I.preX ptr pa) x.1 x.2).run gB = true ∧ ¬ ((∀ b ∈ x.1, Wit i D b.1 (itemB b.2) (if b.1 = 0 then ancB b.2 else itemB b.2)) ∧ ∀ o ∈ x.2, claimX (Wit i D 0) (fun y => Wit i D 1 y y) o)
variable {i ptr pa X g k h}
omit A in
attribute [local irreducible] opn gsX tX gdX okX CelX chkSeal preX chkX leafSeal kx Fam.Dec in
theorem core (f : Finds i X) (eg : GSeal.gv g = gB) (ek : ⇑(k none) = KeccakPerm.f) {x u0 w0 u D} (eu : GSeal.ideal.log g (vG i ptr pa x) u0 = u) (ew : (wK i).log k (vK i X x u) w0 = D)
    (r : ((opn i.1).blockX (opn i.1).kx ((opn i.1).preX ptr pa) x.1 x.2).run gB = true) (z : Down1 τ ρ adv u i ∧ DownY i D) :
    (∀ b ∈ x.1, Wit i D b.1 (itemB b.2) (if b.1 = 0 then ancB b.2 else itemB b.2)) ∧ ∀ o ∈ x.2, claimX (Wit i D 0) (fun y => Wit i D 1 y y) o := by
  have cg : ∀ e ∈ x.2, ∀ c ∈ (chkX i.1 ptr pa e).calls gB, GSeal.prim (· ∈ u) c := fun e m c n => eu ▸
    have ⟨v, s⟩ := GSeal.ideal.log_seq g _ u0 _ (List.mem_map_of_mem m); ((GSeal.up_ok g _).2 v c (eg ▸ n)).imp fun _ y => ⟨s y.1, y.2⟩
  have ck : ∀ p ∈ _, ∀ c, seen p (k none) c → FamilyFormats.prim _ (· ∈ (wK i).log k (vK i X x u) w0) c := fun p m c n =>
    have ⟨v, s⟩ := (wK i).log_seq k _ w0 _ (List.mem_map_of_mem m); ((liftK_ok _ _ p k).2 v c n).imp fun _ y => ⟨s y.1, y.2⟩
  rw [ew] at ck; clear eu ew
  obtain ⟨_, _, o⟩ := i.2
  refine ⟨(((FinSeal τ ρ adv).2.2.2 i).2.2 ptr pa _ _ r).1 _ (fun b m c n => ck _ (List.mem_append_left _ (List.mem_map_of_mem m)) _ (lk_seen ek _ c n)) z.2, fun e s J l y m => ?_⟩
  obtain ⟨_, _, _, a⟩ := z.1 ptr pa e (by
    have y := OP.runs_of_calls _ _ (cg e s); rwa [show (chkX i.1 ptr pa e).run gB = true from (chkX_eq (okX_all o).1.2).trans (run_of (chksSeal_run _ (gd_ok (r ▸ run_runs gB _)).2 e s))] at y)
  obtain ⟨t, -, a, -, b⟩ := f _ _ _ ⟨_, _, a⟩
  simp only [Prod.mk.injEq] at a; have n : e.2.2.1.length - e.2.1 = 2 * t.n := by have := t.len.1; rw [tSeal_k.2, a.2.1, a.2.2.1] at this; omega
  rw [a.2.2.1] at b; rw [n] at l ⊢
  obtain ⟨p, q⟩ := b J l y m
  obtain ⟨v, c⟩ := z.2 _ (Nat.mod_lt J two_pos) y (X u e J) ⟨p.1, fun c v => ck _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, s, List.mem_flatMap.2 ⟨J, List.mem_range.2 (by omega), List.mem_map_of_mem (List.mem_range.2 v)⟩⟩)) (KeccakPrograms.gate (X u e J) c) ⟨_, .head _, Prod.ext rfl ((congrFun ek _).trans (p.2 c v).symm)⟩⟩
  split
  · next d => rw [d] at c; exact ⟨_, q d, v, c⟩
  · rw [show J % 2 = 1 by omega] at c; exact ⟨v, c.1, c.2.1, nofun⟩
attribute [local irreducible] opn gsX tX gdX preX vG vK Down1 DownY claimX blockX Wit in
theorem wins (f : Finds i X) (eg : GSeal.gv g = gB) (ek : ⇑(k none) = KeccakPerm.f) (w : Wins i ptr pa X g k h A) : ¬ Down1 τ ρ adv (GSeal.ideal.log g (aG i ptr pa k h A) ∅) i ∨ ¬ DownY i ((wK i).log k (aK i ptr pa X g h A) ∅) := by
  by_contra z; simp only [not_or, not_not] at z
  obtain ⟨⟨_, a⟩, _, b⟩ := P3.logs2 GSeal.ideal (wK i) g k h A (vG i ptr pa) (vK i X)
  exact w.2 (core f eg ek a b w.1 z)
omit A
attribute [local irreducible] opn gsX tX gdX okX chkX kx Wins Down1 DownY mK mX in
/-- q = calls of A to all oracles; blocks of at most N objects and lists of N words, c calls a check under G; w bounds the op lists and calls of the leaf programs -/
theorem FinYBlocks (f : Finds i X) (eg : GSeal.gv g = gB) (ek : ⇑(k none) = KeccakPerm.f) (A : Ω → _) {q N c w : ℕ}
    (d : ∀ o, P3.Dp (fun x : Blk => x.1.length ≤ N ∧ x.2.length ≤ N ∧ ∀ e ∈ x.2, e.2.2.1.length ≤ N ∧ (chkX i.1 ptr pa e).Dp Any c) (A o) q) (e : ∀ j, ((opn i.1).kx j).hop.size < w ∧ (((famX τ ρ adv).t i).lf j).KP.ncall ≤ w) :
    let I := opn i.1; let n := q + (N * c + (N + N * (N * w)) * w); ∀ nG nK : ℕ, n ≤ nG → nG ≤ nK → (∀ o, (aG i ptr pa k h (A o)).Dp Any n ∧ (aK i ptr pa X g h (A o)).Dp Any n) ∧
    (IH GSeal.ideal (¬ DownG τ ρ adv I.mX ·) (fun o => GSeal.ideal.log g (aG i ptr pa k h (A o)) ∅) nG → IH (wK i) (¬ DownY i ·) (fun o => (wK i).log k (aK i ptr pa X g h (A o)) ∅) nK →
      (pr fun o => Wins i ptr pa X g k h (A o)) ≤ nG * (1 / 2 ^ (128 + I.mX)) + nG ^ 2 / 2 ^ 257 + BlakeCipher.ρ ^ 2 * (nK * (1 / 2 ^ (128 + mK I)) + 5 / 6 * nK ^ 2 / 2 ^ 256)) := by
  intro I n nG nK _ _
  refine ⟨fun o => ⟨(((d o).to (f := GSeal.ideal.ans g)).1.bind (m := N * c) fun x u => (OP.Dp.seq (List.forall_mem_map.2 fun e m => dG (u.2.2 e m).2)).le (Nat.mul_le_mul_right _ (by simpa using u.2.1))).le (by omega),
    ((((d o).to (g := (wK i).ans k)).2.1 _).bind (m := (N + N * (N * w)) * w) fun x u => (OP.Dp.seq (P := Any) (List.forall_mem_map.2 (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun y _ => dK ?_,
      List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ => (OP.Dp.ask fun _ => .ret trivial).le (e 0).1⟩))).le (Nat.mul_le_mul_right _ ?_)).le (by omega)⟩, fun a b => ?_⟩
  · have z : ∀ R : KeccakPrograms.ByteWires.Raw, R.hop.size < w → (KeccakPrograms.ByteWires.check R y.2).Dp Any w := fun R l => by rw [KeccakPrograms.ByteWires.check]; split; exacts [.ret trivial, (ph1_dp _ _ _).le l.le]
    exact z _ (by split <;> exact (e _).1)
  · rw [List.length_map, List.length_append, List.length_map]
    exact Nat.add_le_add u.1 (fm_len u.2.1 fun y m => fm_len (by simpa using (u.2.2 y m).1) fun y _ => by simpa using (e _).2)
  have hc := ((FinSeal τ ρ adv).2.2.2 i).2.1 ∅ nK k ((Ideal.mem_con _).2 fun _ m => (Finset.notMem_empty _ m).elim) fun _ m => (Finset.notMem_empty _ m).elim
  rw [Finset.card_empty, Nat.cast_zero, zero_add] at hc
  exact (pr_or fun c v => (wins (A c) f eg ek v).imp_left (mt fun z => z i le_rfl)).trans (add_le_add (a.le ((FinGSeal _).1 nG)) (b.le hc))
variable (i) in
attribute [local irreducible] opn okX mK DownY QGB QKB in
/-- The two steps against quantum callers of a random function -/
theorem FinQRandom (T : ℕ) : (∀ x, QGB T (¬ DownG τ ρ adv x ·) (1 / 2 ^ (128 + x))) ∧ ((famX τ ρ adv).t i).QKB T (¬ DownY i ·) (1 / 2 ^ (128 + mK (opn i.1))) :=
  have ⟨_, _, o⟩ := i.2; ⟨fun x => (FinGSeal x).2 T, (stepKB (hkX i) tSeal_k.1 (okX_all o).2.1.2.2 mK_seal).imp fun _ => mt (downY · tSeal_k.1)⟩
#print axioms FinYBlocks
#print axioms FinQRandom
end TowerProofs.ByteImages.FTwoLanes.OneAttacker
