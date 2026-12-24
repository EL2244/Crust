import TowerBytes.SingleLaneImageTest
/-! The ladder, stated on the checks of bytes. -/
open Classical
namespace TowerProofs.ByteImages.FOneLane.Im
open TowerProofs.BlakeCipher SliceQuantum Leaf Bt Nt TShort
variable (I : Im) (t : TShort)
/-- a run of items, and a batch on bytes (list, proof) -/
abbrev Bat := List Q × List Dg × ByteArray
/-- y is an item of a run whose digest is that of a batch that passes; all calls are in B -/
def EvB (B : Rows.In × Rows.Out → Prop) (V : List Bat) (y : Dg) : Prop := ∃ v ∈ V, (I.batch v.2.1 v.2.2).Runs B true ∧ (∃ d, SlotProgramsModel.Dig B 1 v.1 d ∧ SlotProgramsModel.Dig B 1 (wds v.2.1) d) ∧ ∃ J, 2 * J < I.nb ∧ y = item v.1 J
/-- L = leaf tables decoded from the seals of ev, V = batches cut from the clients that are decoded from its tops -/
def Got (D : LgShort) (ev : List (ℕ × List Dg × ByteArray)) (L : Lv0) (V : List Bat) : Prop := ∃ U : List t.St, U.map (fun x => (x.i.1, x.L)) = ev.map (fun e => (e.1, e.2.1)) ∧
  (L.length ≤ (U.map fun x => 2 ^ ((t.F x.i).gg + 3)).sum ∧ ∀ y ∈ L, ∃ x ∈ U, ∃ f W J, t.DecShort D x f W ∧ y = (t.slot x.i x.L J, f J)) ∧ V.length ≤ (U.map fun x => 2 ^ (t.F x.i).gg).sum ∧
  ∀ v ∈ V, ∃ x ∈ U, ∃ f W J d, t.DecShort D x f W ∧ v.1 = t.run x.i x.L J ∧ SlotProgramsModel.Dig RealB 1 v.1 d ∧ (wds v.2.1, v.2.2) = I.cut (W J) d
/-- blocks that pass on logged calls of G: the same play is won with the same bare leaves, decoded leaf tables and decoded batches -/
def DownG (D : LgShort) : Prop := ∀ ptr pa lf ev, (I.block (I.pre ptr pa) lf ev).Runs (GSeal.prim (· ∈ D)) true → ∃ L V, I.Got t D ev L V ∧
  ∀ g : Game, g.1 (· ∈ lf.map itemB ++ ev.flatMap (·.2.1)) → g.1 fun y => (I.Bare RealK lf y ∨ t.EvBase RealK L y) ∨ I.EvB RealB V y
/-- batches that pass on logged calls of BLAKE3's cipher decode to leaf tables -/
def DownH (D : t.Lg) : Prop := (∀ V : List Bat, ∃ L' : Lv0, L'.length ≤ V.length * I.nb ∧ (∀ y ∈ L', ∃ v ∈ V, ∃ f J, t.Dec D 0 f ∧ y = (item v.1 J, f J)) ∧
    ∀ lf L (g : Game), g.1 (fun y => (I.Bare RealK lf y ∨ t.EvBase RealK L y) ∨ I.EvB (prim t.π (· ∈ D)) V y) → g.1 fun y => I.Bare RealK lf y ∨ t.EvBase RealK (L ++ L') y) ∧
  ∀ L p, (I.batch L p).Runs (prim t.π (· ∈ D)) true → ∃ f, t.Dec D 0 f ∧ ∀ J y, L[J]? = some y → t.Row RealK y (f J)
variable {t} (h : t.Ok)
/-- leaves on bytes and leaf tables that pass on logged calls of Keccak-f decode to witnesses of the cell circuit -/
def DownK (D : t.toLf.Lg) : Prop := ∀ lf (L : Lv0), ∃ W : List (ℕ → TowerField.K), W.length ≤ lf.length + L.length ∧ (∀ w ∈ W, Lf.Dec h.1.1 D w) ∧
  ∀ g : Game, g.1 (fun y => I.Bare (FamilyFormats.prim t.κ (· ∈ D)) lf y ∨ t.EvBase (FamilyFormats.prim t.κ (· ∈ D)) L y) → g.1 fun y => ∃ w ∈ W, t.Cell y w
variable {I}
omit h in
theorem Sound.downG (s : I.Sound t) {D} (k : t.KnowShort D) : I.DownG t D := fun _ _ lf ev r => by
  obtain ⟨U, u, e⟩ := s.block _ _ _ _ _ r; obtain ⟨L, V, x, y, z⟩ := red2 k [] U
  obtain ⟨V', a, b, c⟩ := pool (A := fun v => v ∈ V ∧ t.RowB v.1 RealB v.2.1 v.2.2) (R := fun v l => ∀ J < t.bs v.1, I.EvB RealB l (item v.2.2 J))
    (P := fun v : Bat => ∃ x ∈ U, ∃ f W J d, t.DecShort D x f W ∧ v.1 = t.run x.i x.L J ∧ SlotProgramsModel.Dig RealB 1 v.1 d ∧ (wds v.2.1, v.2.2) = I.cut (W J) d) (fun _ => 1) (fun v ⟨m, r⟩ => by
      obtain ⟨x, n, f, W, J, p, rfl⟩ := y.2 v m; obtain ⟨L, d, q, r, w⟩ := s.back _ _ _ _ r
      exact ⟨[(_, L, _)], le_rfl, List.forall_mem_singleton.2 ⟨x, n, f, W, J, d, p, rfl, w.1, Prod.ext q rfl⟩, fun l i j o => ⟨_, i (.head _), r, ⟨d, w⟩, j, by rw [s.num.2] at o; omega, rfl⟩⟩) V
  refine ⟨L, V', ⟨U, u, x, a.trans (by simpa using y.1), b⟩, fun g => g.2 _ _ fun y m => (e y m).elim (.inl ∘ .inl) fun q => (z y q).imp .inr ?_⟩
  rintro ⟨v, o, r, J, n, rfl⟩; exact c _ (List.Subset.refl _) v o ⟨o, r⟩ J n
omit h in
theorem Sound.downH (s : I.Sound t) {D} (k : t.KnowB D) : I.DownH t D := by
  refine ⟨fun V => (pool (A := fun v => v ∈ V ∧ t.Pass (prim t.π (· ∈ D)) 0 v.1) (R := fun v l => ∀ J, 2 * J < I.nb → t.EvBase RealK l (item v.1 J)) (fun _ => I.nb) (fun v r => ?_) V).imp fun L' a => ⟨by simpa using a.1, a.2.1, fun lf L g => g.2 _ _ ?_⟩, fun L p r => ?_⟩
  · obtain ⟨f, d, g⟩ := k.1.1 _ _ r.2
    exact ⟨(List.range _).map fun J => (item v.1 J, f J), by rw [List.length_map, List.length_range], List.forall_mem_map.2 fun J _ => ⟨v, r.1, f, J, d, rfl⟩, fun l i J n => ⟨_, i (List.mem_map_of_mem (List.mem_range.2 (by omega))), g J (s.num.1 ▸ n)⟩⟩
  · rintro _ ((b | ⟨_, m, r⟩) | ⟨v, m, r, ⟨d, p, q⟩, J, n, rfl⟩)
    exacts [.inl b, .inr ⟨_, List.mem_append_left _ m, r⟩, .inr (a.2.2 _ (List.subset_append_right _ _) v m ⟨m, k.1.2 _ _ _ _ q p ▸ (s.batch _ _ _ r).1⟩ J n)]
  · obtain ⟨p, l⟩ := s.batch _ _ _ r
    refine (k.1.1 _ _ p).imp fun f x => ⟨x.1, fun J y e => ?_⟩
    obtain ⟨n, rfl⟩ := List.getElem?_eq_some_iff.1 e
    have := item_wds (f := (L.getD · ⟨0, 0, 0, 0⟩)) n
    rw [show (List.range L.length).map _ = L from List.ext_getElem (by simp) fun i _ u => by simp [u], List.getD_eq_getElem _ _ n] at this
    exact this ▸ x.2 J (by have := s.num.1; omega)
theorem Sound.downK (s : I.Sound t) {D} (k : Lf.Know h.1.1 D) : I.DownK h D := fun lf L => by
  obtain ⟨L', l, -, q⟩ := pool (A := fun b => (I.leaf b).Runs (KeccakPrograms.ByteWires.onL (FamilyFormats.prim t.κ (· ∈ D))) true) (P := fun _ => True) (R := fun b l => t.EvBase (FamilyFormats.prim t.κ (· ∈ D)) l (itemB b)) (fun _ => 1)
    (fun b r => have ⟨ln, r⟩ := s.leaf b _ r; ⟨[(_, ln)], le_rfl, fun _ _ => trivial, fun _ i => ⟨ln, i (.head _), r⟩⟩) lf
  refine (downList h k (L' ++ L)).imp fun W a => ⟨a.1.trans (by simpa using l), a.2.1, fun g w => a.2.2 g (g.2 _ _ ?_ w)⟩
  rintro _ (⟨b, m, r, rfl⟩ | ⟨_, m, r⟩); exacts [q _ (List.subset_append_left _ _) b m r, ⟨_, List.mem_append_right _ m, r⟩]
theorem Sound.ladder (s : I.Sound t) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129) :
    (∀ A : OP _ _ β, (∀ ω, (A.calls (GSeal.ideal.ans ω)).length ≤ Q) → GSeal.ideal.Pr (fun ω => ¬ I.DownG t (GSeal.ideal.log ω A ∅)) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257) ∧
    (∀ A : OP _ _ β, (∀ ω, (A.calls ((ideal t.π (hJ h.1)).ans ω)).length ≤ Q) → (ideal t.π (hJ h.1)).Pr (fun ω => ¬ I.DownH t ((ideal t.π (hJ h.1)).log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q) ∧
    ∀ A : OP _ _ β, (∀ ω, (A.calls (t.toLf.I1.ans ω)).length ≤ Q) → t.toLf.I1.Pr (fun ω => ¬ I.DownK h (t.toLf.I1.log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (1 / 2) Q :=
  ⟨fun A a => (Ideal.Pr_mono _ fun _ => mt s.downG).trans (stepG h A a), fun A a => (Ideal.Pr_mono _ fun _ => mt s.downH).trans (stepH h q0 A a), fun A a => (Ideal.Pr_mono _ fun _ => mt (s.downK h)).trans (Lf.step0' _ q0 A a)⟩
omit h
/-- End. One test on the bytes m of the image gives: the pin is G's digest of m; the three steps on the checks that are read from m; the floor for the ledger; the hash calls under each signature row. -/
theorem fin {σ τ ρ : Type} {m} {a : ListProofImage.Ad σ} {f c} {aL : AdL τ ρ} {n cols pin} (o : (opn m).ok a f aL c n cols pin = true) : GSeal.ImagePinning.fdOf GSeal.ImagePinning.gB m = pin ∧ ∃ (t : TShort) (h : t.Ok), t = ((opn m).tShort a f).norm ∧
    (∀ (β : Type) (Q : ℕ), Q ≤ 2 ^ 129 →
      (∀ A : OP _ _ β, (∀ ω, (A.calls (GSeal.ideal.ans ω)).length ≤ Q) → GSeal.ideal.Pr (fun ω => ¬ (opn m).DownG t (GSeal.ideal.log ω A ∅)) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257) ∧
      (∀ A : OP _ _ β, (∀ ω, (A.calls ((ideal t.π (hJ h.1)).ans ω)).length ≤ Q) → (ideal t.π (hJ h.1)).Pr (fun ω => ¬ (opn m).DownH t ((ideal t.π (hJ h.1)).log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q) ∧
      ∀ A : OP _ _ β, (∀ ω, (A.calls (t.toLf.I1.ans ω)).length ≤ Q) → t.toLf.I1.Pr (fun ω => ¬ (opn m).DownK h (t.toLf.I1.log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (1 / 2) Q) ∧
    (∀ P S s (W : List (ℕ → TowerField.K)), (led c P S s).1 (fun y => ∃ w ∈ W, t.Cell y w) → WitW c.C c.Γ t.zb t.cap W S P c.r s ∨ Brk c.C (QW c.C t.zb t.cap W S)) ∧
    ∀ W k y u, (envW c.C c.Γ t.zb t.cap W).Vf k y u → SignatureCalls.HashHalf (LgW t.zb t.cap W) c.ak k y u n :=
  have ⟨⟨p, h, s⟩, k, g⟩ := ok_all o; ⟨p, _, h, rfl, fun _ _ => s.ladder h, fun _ _ _ _ => floor k, fun _ _ _ _ => Ce.vf_hash g⟩
#print axioms fin
end TowerProofs.ByteImages.FOneLane.Im
