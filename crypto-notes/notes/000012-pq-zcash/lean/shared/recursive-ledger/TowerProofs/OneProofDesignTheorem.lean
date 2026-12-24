import TowerProofs.TreeAssembly
import TowerProofs.TruthTagWorld
import TowerProofs.KeccakLeafLayout
/-! The one-proof design: leaves on Keccak-f, nodes and ledger on BLAKE3. The record theorem once (fit_anchored, witness_of_accept), then two ideal worlds: C (a certificate for each call) and J (a judge tags each object). -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs
theorem Ideal.Step.mono {Q E : Type} {I : Ideal Q E} {R M u v u' v'} (s : I.Step R M u v) (a : u ≤ u') (b : v ≤ v') : I.Step R M u' v' :=
  fun D q h n => (s D q h n).trans (by gcongr)
/-- a call touches one primitive: the errors do not add -/
theorem Ideal.Step.both {Q1 E1 Q2 E2 : Type} {I : Ideal Q1 E1} {J : Ideal Q2 E2} {R S M u v} (s : I.Step R M u v) (t : J.Step S M u v) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (I.prod J).Step (fun D => R D.toLeft ∨ S D.toRight) M u v := by
  intro D q h n
  rw [not_or] at n
  cases q with
  | inl q => exact le_trans (Nat.cast_le.mpr (card_le_card fun ω m => mf.mpr ((mf.mp m).imp_right fun r => r.resolve_right fun r => n.2 (by convert r using 1; ext; simp)))) (s.left hu hv D _ h n.1)
  | inr q => exact le_trans (Nat.cast_le.mpr (card_le_card fun ω m => mf.mpr ((mf.mp m).imp_right fun r => r.resolve_left fun r => n.1 (by convert r using 1; ext; simp)))) (t.right hu hv D _ h n.2)
theorem Fmt.Acc.bind {In Out X Msg S α β : Type} {σ : Sig In Out} {F : Fmt σ X Msg S} {B x} {p : IOP Msg Out S α} {k : α → IOP Msg Out S β} {pre suf a b}
    (h : F.Acc B x p pre suf a) (g : F.Acc B x (k a) (pre ++ suf) [] b) : F.Acc B x (p.bind k) pre suf b := by
  induction h with
  | ret => rwa [List.append_nil] at g
  | send _ ih => exact .send (ih (by simpa using g))
  | commit _ ih => exact .commit (ih (by simpa using g))
  | coin a b _ ih => exact .coin a b (ih (by simpa using g))
  | read a b _ ih => exact .read a b (ih g)
namespace IOP
variable {Msg Cell S α RU : Type}
/-- the virtual end of a verifier of world J: read the handle's vector and test the claimed value -/
noncomputable def peek (l i : ℕ) (chk : S → RU → Prop) (ru : α → RU) (a : α) : IOP Msg Cell S (α × S) := .read l i fun w => if chk w (ru a) then .ret (a, w) else .rej
variable [Fintype Cell]
theorem peek_safe {ε l i} {chk : S → RU → Prop} {ru : α → RU} {V : α → S → Prop} {q : IOP Msg Cell S α} {T}
    (h : q.Safe ε (fun T a => ∀ w, (T[l]?.bind fun u => u i) = some w → chk w (ru a) → V a w) T) : (q.bind (peek l i chk ru)).Safe ε (fun _ a => V a.1 a.2) T :=
  (safe_bind _ _ _).mpr (h.mono le_rfl fun _ a _ x w e => by show Safe _ _ (if _ then _ else _) _; split; exacts [x w e ‹_›, trivial])
/-- The kernel of world J keeps knowledge soundness. front fixes the handle (table l) and the table E0; after the coin c, back proves V of E0 and the claim on E0;
two vectors pass one claim at the point pt c for few c. -/
theorem kernel_safe {σ P U : Type} {ε l i n} (he : 0 ≤ ε) {chk : S → P × U → Prop} {ru : α → P × U} {V : α → S → Prop} (pt : Cell → P) (E0 : List (Tab S) → σ → S)
    (hc : ∀ w w', w ≠ w' → (#{c | ∃ u, chk w (pt c, u) ∧ chk w' (pt c, u)} : ℝ) ≤ ε * Fintype.card Cell) {front : IOP Msg Cell S σ} {back : σ → Cell → IOP Msg Cell S α} {T}
    (h : front.Safe ε (fun T s => l < T.length ∧ ∀ c, (back s c).Safe ε (fun _ a => (ru a).1 = pt c ∧ V a (E0 T s) ∧ chk (E0 T s) (ru a)) T) T) :
    (front.bind fun s => .coin n (back s)).Safe ε (fun T a => ∀ w, (T[l]?.bind fun u => u i) = some w → chk w (ru a) → V a w) T := by
  refine (safe_bind _ _ _).mpr (h.mono le_rfl fun T s _ ⟨a, b⟩ => ?_)
  have : ∀ c, ¬ (back s c).Safe ε (fun T a => ∀ w, (T[l]?.bind fun u => u i) = some w → chk w (ru a) → V a w) T →
      ∃ w, (T[l]?.bind fun u => u i) = some w ∧ w ≠ E0 T s ∧ ∃ u, chk w (pt c, u) ∧ chk (E0 T s) (pt c, u) := fun c x => by_contra fun y => x ((b c).mono le_rfl fun T' r ⟨t, e⟩ z w p k => by
    rw [← e, List.getElem?_append_left a] at p
    exact by_contra fun v => y ⟨w, p, fun q => v (q ▸ z.2.1), (ru r).2, z.1 ▸ k, z.1 ▸ z.2.2⟩)
  refine Fmt.card_of_ex he fun c0 x => ?_
  obtain ⟨w, p, ne, -⟩ := this c0 x
  exact le_trans (Fmt.card_mono fun c y => by obtain ⟨w', p', -, z⟩ := this c y; cases p.symm.trans p'; exact z) (hc w _ ne)
end IOP
namespace BlakeCipher
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
/-- a leaf system on Keccak-f; Tru = the matrix claims that it exports -/
structure KL (κ : FamilyFormats.Par) (G : Type) where
  N : FamilyFormats.KFm κ
  (α W : Type)
  p : N.X → IOP FamilyFormats.St (FamilyFormats.Cell0 κ) (List K) α
  E : N.X → List (Tab (List K)) → α → W
  Tru : N.X → α → Prop
  Valid : N.X → α → W → Prop
  gates : N.X → W → List G
  lst : α → Leaf.Dg
  /-- set-up calls (the chains that give cid) -/
  D0 : Finset (FamilyFormats.St × FamilyFormats.Cell κ)
namespace KL
variable {κ : FamilyFormats.Par} {G : Type} (l : KL κ G)
def Φ (f : l.N.X) (T : List (Tab (List K))) (a : l.α) : Prop := l.Tru f a → l.Valid f a (l.E f T a)
def Bad (ε : ℝ) := l.N.fmt.Bad ε (fun f => FamilyFormats.up (l.p f)) l.Φ
/-- seen from the tree, an extracted leaf is a witness in clear -/
@[reducible] noncomputable def node (π : Par) : Node (sig π) G := ⟨l.N.X × l.α, l.W, Unit, l.W, l.W,
  ⟨Unit, fun _ _ _ _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ _ _ => False, fun _ => id, fun _ => id, id, nofun, nofun, id, nofun⟩,
  fun x => .send 0 fun w => if l.Valid x.1 x.2 w then .ret w else .rej, fun _ _ w => w, fun _ _ => True, fun x _ w => l.Valid x.1 x.2 w, fun x => l.gates x.1⟩
theorem step (hK : κ.J + 1 ≤ 2 ^ 16) {ε : ℝ} (he : (#κ.C0 + 1) / 2 ^ 256 ≤ ε) : (FamilyFormats.ideal κ hK).Step ((FamilyFormats.sig κ).Rb (l.Bad ε)) (2 ^ 130) (ρ ^ 2 * ε) (ρ ^ 2 * (2 / 2 ^ 256)) :=
  FamilyFormats.step κ hK he (fun B x => by convert l.N.fmt.bad_density _ l.Φ (le_trans (by positivity) he) B x; rfl) fun _ _ ⟨_, _, _, c, _⟩ => l.N.chain_w c
end KL
namespace Build
variable {π : Par} {κ : FamilyFormats.Par} {n0 : ℕ} {Cert T : Type} (b0 : Build π n0 Cert) (l : KL κ (Gt Cert))
/-- the tree of b0 over the leaves l -/
@[reducible] noncomputable def on : Build π n0 Cert := { b0 with L := l.node π, lst := fun x => l.lst x.2 }
variable (vN : b0.N.X → b0.W → List T) (Nd : Log In (Cell π) → (T → Prop) → b0.N.X → List Leaf.Dg → Prop) (Lf : (T → Prop) → Leaf.Dg → Prop)
/-- All hypotheses. vN = a node's gates other than BLAKE3 calls (Keccak calls, tags), Vt = those in the record; Nd, Lf = a node's, a leaf's verifier accepted. -/
structure HypW (ε : ℝ) : Prop where
  nodeRBR : ∀ f, (b0.p f).Safe ε (fun T a => b0.Valid f a (b0.E f T a)) []
  leafRBR : ∀ f, (l.p f).Safe ε (l.Φ f) []
  nodeCert : ∀ f a w, b0.Valid f a w → ∀ g ∈ b0.gates f w, b0.V g
  leafCert : ∀ f a w, l.Valid f a w → ∀ g ∈ l.gates f w, b0.V g
  nodeRows : ∀ B Iss Vt f a w, (b0.on l).sys.Fn B Iss → b0.Valid f a w → (∀ g ∈ b0.gates f w, Iss g) → (∀ v ∈ vN f w, Vt v) →
    b0.R.Rel b0.c (b0.Is B) (fun ch S => b0.R.rank ch < b0.R.rank f ∧ Nd B Vt ch S) (Lf Vt) f (b0.st a)
  leafRows : ∀ h B Iss f a w, (∀ e, B e → h e.1 = e.2) → (b0.on l).sys.Fn B Iss → l.Valid f a w → (∀ g ∈ l.gates f w, Iss g) →
    b0.c.Item (b0.sys.m.env h Iss) (b0.sys.m.Q h B) (l.lst a)
  wt : ∀ f, b0.R.WT f
  ws : ∀ f, b0.R.WS f
  fit : Fit b0.H b0.c b0.R.auto
/-- The same with a measure μ that may read the statement (cyclic history); Nm n = accepted, with measure below n. -/
structure HypM (μ : b0.N.X → b0.α → ℕ) (Nm : Log In (Cell π) → (T → Prop) → ℕ → b0.N.X → List Leaf.Dg → Prop) (ε : ℝ) : Prop where
  nodeRBR : ∀ f, (b0.p f).Safe ε (fun T a => b0.Valid f a (b0.E f T a)) []
  leafRBR : ∀ f, (l.p f).Safe ε (l.Φ f) []
  nodeCert : ∀ f a w, b0.Valid f a w → ∀ g ∈ b0.gates f w, b0.V g
  leafCert : ∀ f a w, l.Valid f a w → ∀ g ∈ l.gates f w, b0.V g
  nodeRows : ∀ B Iss Vt f a w, (b0.on l).sys.Fn B Iss → b0.Valid f a w → (∀ g ∈ b0.gates f w, Iss g) → (∀ v ∈ vN f w, Vt v) →
    b0.R.Rel b0.c (b0.Is B) (Nm B Vt (μ f a)) (Lf Vt) f (b0.st a)
  leafRows : ∀ h B Iss f a w, (∀ e, B e → h e.1 = e.2) → (b0.on l).sys.Fn B Iss → l.Valid f a w → (∀ g ∈ l.gates f w, Iss g) →
    b0.c.Item (b0.sys.m.env h Iss) (b0.sys.m.Q h B) (l.lst a)
  wt : ∀ f, b0.R.WT f
  ws : ∀ f, b0.R.WS f
  fit : Fit b0.H b0.c b0.R.auto
/-- the bad event of the two logs, with the event of the derived-pointer option -/
def RbPointer (ε : ℝ) (D : Finset (In × Cell π ⊕ FamilyFormats.St × FamilyFormats.Cell κ)) : Prop :=
  ((sig π).Rb ((b0.on l).sys.Bad ε) D.toLeft ∨ ∃ e ∈ D.toLeft, BadK π b0.c b0.R.auto (· ∈ D.toLeft) e) ∨ (FamilyFormats.sig κ).Rb (l.Bad ε) D.toRight
variable {b0 l vN Nd Lf} {ε : ℝ}
theorem HypW.toM (H : HypW b0 l vN Nd Lf ε) : HypM b0 l vN Lf (fun f _ => b0.R.rank f) (fun B Vt n ch S => b0.R.rank ch < n ∧ Nd B Vt ch S) ε :=
  ⟨H.1, H.2, H.3, H.4, H.5, H.6, H.7, H.8, H.9⟩
/-- The record theorem for the tree under cuN and cuL: the gates of the tables decoded for accepted objects are in the record -/
theorem fit_anchored {μ Nm} (H : HypM b0 l vN Lf μ Nm ε) {D h Iss Vt s} (n : ¬ RbPointer b0 l ε D) (hh : ∀ e ∈ D.toLeft, h e.1 = e.2) (fn : (b0.on l).sys.Fn (· ∈ D.toLeft) Iss)
    (cuN : ∀ k f S, Nm (· ∈ D.toLeft) Vt k f S → ∃ tr a, μ f a < k ∧ b0.N.fmt.Acc (· ∈ D.toLeft) f (b0.N.ver b0.p f) [] tr a ∧ b0.st a = S ∧ let w := b0.E f (b0.N.fmt.tabs (· ∈ D.toLeft) f tr) a
      b0.Valid f a w → (∀ g ∈ b0.gates f w, Iss g) ∧ ∀ v ∈ vN f w, Vt v)
    (cuL : ∀ y, Lf Vt y → ∃ f tr a, l.N.fmt.Acc (· ∈ D.toRight) f (FamilyFormats.up (l.p f)) [] tr a ∧ l.Tru f a ∧ l.lst a = y ∧ let w := l.E f (l.N.fmt.tabs (· ∈ D.toRight) f tr) a
      l.Valid f a w → ∀ g ∈ l.gates f w, Iss g)
    {Nv} (nv : ∀ f S, Nv f S → ∃ k, Nm (· ∈ D.toLeft) Vt k f S) (c : (b0.on l).Chain (· ∈ D.toLeft) Nv (Lf Vt) h Iss s) : (b0.on l).sys.Wit h (· ∈ D.toLeft) Iss s := by
  rw [RbPointer, not_or, not_or] at n
  refine System.accept_gives_witness (s := (b0.on l).sys) (vg := fun i => match i with | true => vN | false => fun _ _ => []) (rank := fun it => match it with | ⟨true, f, _, a⟩ => μ f a + 1 | ⟨false, _, _, _⟩ => 0) (Vt := Vt)
    (Imp := fun B Vt n f => (∃ x S k, Nm B Vt k x S ∧ k < n ∧ f = .pure (b0.R.Mean b0.c x S)) ∨ ∃ y, Lf Vt y ∧ 0 < n ∧ f = .pure fun E Q => b0.c.Item E Q y)
    ⟨⟨fun i x => ?_, fun i B x tr z c => ?_, fun i => ?_⟩, fun h B Iss Vt it w hh fn v g t f e => ?_, fun h B Iss hh fn => ax H.fit (b0.R.auto_ok H.ws) fn.col (fun e m x => fn.zero e m (.inr x)) fn.extra⟩
    n.1.1 hh fn ?_ fun _ => c.rule hh (axK H.fit (b0.R.auto_ok H.ws) fn.col (fun e m x => fn.zero e m (.inr x)) fun e m x => n.1.2 ⟨e, m, x⟩)
      (fun x S k => have ⟨m, k⟩ := nv x S k; ⟨_, .inl ⟨x, S, m, k, Nat.lt_succ_self _, rfl⟩⟩) fun y k => ⟨1, .inr ⟨y, k, Nat.one_pos, rfl⟩⟩
  · cases i
    · intro w; show IOP.Safe _ _ (if _ then _ else _) _; split; exacts [fun _ => ‹_›, trivial]
    · exact b0.N.ver_safe ((H.nodeRBR x).mono le_rfl fun _ _ _ v _ => v)
  · cases i
    · cases c
    · exact decide_eq_true c.choose_spec.1.abs
  · cases i
    exacts [fun x _ w => H.leafCert x.1 x.2 w, H.nodeCert]
  · subst e
    obtain ⟨_ | _, x, tr, a⟩ := it
    · exact .sem fun _ _ => H.leafRows h B Iss x.1 x.2 w hh fn v g
    · exact .use (.refl fun _ => .prem) fun u => .sem fun J _ => Regy.mean_step (b0.R.auto_ok H.ws) (Is.is (b := b0) hh) J (fun ch S k => (u _ (.inl ⟨ch, S, _, k, Nat.lt_succ_self _, rfl⟩)).iu)
        (fun y k => (u _ (.inr ⟨y, k, Nat.succ_pos _, rfl⟩)).iu) (H.wt x) (H.nodeRows B Iss Vt x a w fn v g t)
  · rintro k _ (⟨x, S, m, a0, r, rfl⟩ | ⟨y, a0, r, rfl⟩)
    · obtain ⟨tr, a, q, u, rfl, v⟩ := cuN m x S a0
      exact ⟨⟨true, x, tr, a⟩, ⟨u, trivial, trivial⟩, lt_of_le_of_lt q r, rfl, v⟩
    · obtain ⟨f, tr, a, u, t, rfl, v⟩ := cuL y a0
      have x := l.N.fmt.readout (ver := fun f => FamilyFormats.up (l.p f)) (fun _ _ => id) n.2 (FamilyFormats.up_safe (H.leafRBR f)) u t
      exact ⟨⟨false, (f, a), [.msg _], _⟩, ⟨.send (by rw [if_pos x]; exact .ret), trivial, trivial⟩, r, rfl, fun _ => ⟨v x, fun _ m => by cases m⟩⟩
theorem witness_of_accept (H : HypW b0 l vN Nd Lf ε) {D h Iss Vt s} (n : ¬ RbPointer b0 l ε D) (hh : ∀ e ∈ D.toLeft, h e.1 = e.2) (fn : (b0.on l).sys.Fn (· ∈ D.toLeft) Iss)
    (cuN : ∀ f S, Nd (· ∈ D.toLeft) Vt f S → ∃ tr a, b0.N.fmt.Acc (· ∈ D.toLeft) f (b0.N.ver b0.p f) [] tr a ∧ b0.st a = S ∧ let w := b0.E f (b0.N.fmt.tabs (· ∈ D.toLeft) f tr) a
      b0.Valid f a w → (∀ g ∈ b0.gates f w, Iss g) ∧ ∀ v ∈ vN f w, Vt v)
    (cuL : ∀ y, Lf Vt y → ∃ f tr a, l.N.fmt.Acc (· ∈ D.toRight) f (FamilyFormats.up (l.p f)) [] tr a ∧ l.Tru f a ∧ l.lst a = y ∧ let w := l.E f (l.N.fmt.tabs (· ∈ D.toRight) f tr) a
      l.Valid f a w → ∀ g ∈ l.gates f w, Iss g)
    (c : (b0.on l).Chain (· ∈ D.toLeft) (Nd (· ∈ D.toLeft) Vt) (Lf Vt) h Iss s) : (b0.on l).sys.Wit h (· ∈ D.toLeft) Iss s :=
  fit_anchored H.toM n hh fn (fun _ f S k => (cuN f S k.2).imp fun _ x => x.imp fun _ y => ⟨k.1, y⟩) cuL (fun _ _ k => ⟨_, Nat.lt_succ_self _, k⟩) c
variable (π κ) (hJ : π.J + 1 ≤ 2 ^ 40) (hK : κ.J + 1 ≤ 2 ^ 16)
/-- The ideal model: BLAKE3's cipher and Keccak-f, independent, both directions -/
@[reducible] noncomputable def I2 := (ideal π hJ).prod (FamilyFormats.ideal κ hK)
abbrev QyLog := (In ⊕ (D × D) × Out) ⊕ FamilyFormats.St ⊕ FamilyFormats.St
abbrev En2 := In × Cell π ⊕ FamilyFormats.St × FamilyFormats.Cell κ
variable {π κ} (b0 l)
/-- sizes of the set-up -/
structure Small (ε : ℝ) : Prop where
  he : 1 / 2 ^ 168 ≤ ε
  h0 : ¬ (sig π).Rb ((b0.on l).sys.Bad ε) b0.D0
  hk : ∀ e ∈ b0.D0, ¬ BadK π b0.c b0.R.auto (· ∈ b0.D0) e
  h1 : ¬ (FamilyFormats.sig κ).Rb (l.Bad ε) l.D0
  c0 : #π.C0 ≤ 2 ^ 40 ∧ #κ.C0 ≤ 2 ^ 40 ∧ #(b0.D0.disjSum l.D0) ≤ 2 ^ 38 ∧ #b0.R.auto.tops * b0.c.N ≤ 2 ^ 55
noncomputable def bnd (ε Q : ℝ) : ℝ := ρ ^ 2 * (Q * (ε + 1 / 2 ^ 200 + 1 / 2 ^ 215) + 3 / 2 * Q ^ 2 / 2 ^ 256)
variable {b0 l}
theorem step2 (F : Fit b0.H b0.c b0.R.auto) (ws : ∀ f, b0.R.WS f) (S : Small b0 l ε) : ∃ u v, 0 ≤ u ∧ 0 ≤ v ∧ (I2 π κ hJ hK).Step (RbPointer b0 l ε) (2 ^ 130) u v ∧ ∀ Q : ℕ, Q * (u + v * #(b0.D0.disjSum l.D0)) + v * (Q ^ 2 / 2) ≤ bnd ε Q := by
  have he := S.he
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  have r0 := zero_le_one.trans rho1
  have a : (#π.C0 : ℝ) ≤ 2 ^ 40 := by exact_mod_cast S.c0.1
  have k : (#κ.C0 : ℝ) ≤ 2 ^ 40 := by exact_mod_cast S.c0.2.1
  have d : (#(b0.D0.disjSum l.D0) : ℝ) ≤ 2 ^ 38 := by exact_mod_cast S.c0.2.2.1
  have p : (#b0.R.auto.tops * b0.c.N : ℝ) ≤ 2 ^ 55 := by exact_mod_cast S.c0.2.2.2
  refine ⟨_, _, by positivity, by positivity, (stepK F (b0.R.auto_ok ws) hJ (he.trans (le_add_of_nonneg_right (by positivity))) (bad_dens (b := b0.on l) e0) (bad_cl nofun)).both ((l.step hK (by linarith)).mono ?_ (by gcongr; norm_num)) (by positivity) (by positivity), fun Q => ?_⟩
  · rw [add_assoc, add_assoc]; gcongr; exact le_add_of_nonneg_right (by positivity)
  · have : (#π.C0 + 1) / 2 ^ 256 + #b0.R.auto.tops * b0.c.N / 2 ^ 256 + #b0.R.auto.tops * b0.c.N / 2 ^ 256 + 2 / 2 ^ 256 + 3 / 2 ^ 256 * #(b0.D0.disjSum l.D0) ≤ (1 / 2 ^ 200 + 1 / 2 ^ 215 : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) Q)) (pow_nonneg r0 2)
    unfold bnd; linarith
theorem Small.start (S : Small b0 l ε) : ¬ RbPointer b0 l ε (b0.D0.disjSum l.D0) := by rw [RbPointer, toLeft_disjSum, toRight_disjSum]; exact not_or.mpr ⟨not_or.mpr ⟨S.h0, fun ⟨e, m, x⟩ => S.hk e m x⟩, S.h1⟩
theorem fnGr {ω D Iss} (g : ∀ e ∈ D, (I2 π κ hJ hK).Gr ω e) (d0 : b0.D0.disjSum l.D0 ⊆ D) (n : ¬ RbPointer b0 l ε D) (is : ∀ x : Gt Cert, Iss x → ∃ e, .inl e ∈ D ∧ Shows π e x.1) :
    (∀ e ∈ D.toLeft, (two π hJ).fw ω.1 e.1 = e.2) ∧ (b0.on l).sys.Fn (· ∈ D.toLeft) Iss ∧ FamilyFormats.Law κ (· ∈ D.toRight) :=
  have a : ∀ e ∈ D.toLeft, (two π hJ).fw ω.1 e.1 = e.2 := fun _ m => g _ (mem_toLeft.mp m)
  ⟨a, System.fn' (fun r => n (.inl (.inl r))) a (fun _ m => mem_toLeft.mpr (d0 (inl_mem_disjSum.mpr m))) (law π hJ a) fun x i => (is x i).imp fun _ y => ⟨mem_toLeft.mpr y.1, y.2⟩,
    FamilyFormats.law κ hK fun _ m => g _ (mem_toRight.mp m)⟩

/-! ### World C: a certificate for each call -/
section Construct
variable (b0 l) (kg : b0.N.X → b0.W → List ((FamilyFormats.St × FamilyFormats.St) × Cert)) (V : (In × Out ⊕ FamilyFormats.St × FamilyFormats.St) × Cert → Prop) (sg : In × Out ⊕ FamilyFormats.St × FamilyFormats.St → Cert)
  (A : CP QyLog (En2 π κ) (In × Out ⊕ FamilyFormats.St × FamilyFormats.St) Cert SealedCell.Led) (ω : (I2 π κ hJ hK).Ω)
def Sh : En2 π κ → In × Out ⊕ FamilyFormats.St × FamilyFormats.St → Prop | .inl e, .inl g => Shows π e g | .inr e, .inr g => FamilyFormats.Shows κ e g | _, _ => False
/-- the byte-level leaf verifier accepted on the Keccak calls Vt -/
def LfC (Vt : FamilyFormats.St × FamilyFormats.St → Prop) (y : Leaf.Dg) : Prop := ∃ f a, FamilyFormats.Ex Vt l.N f (l.p f) (some (l.N.cid f)) [] [] a ∧ l.Tru f a ∧ l.lst a = y
def NdM (μ : b0.N.X → b0.α → ℕ) (B : Log In (Cell π)) (n : ℕ) (f : b0.N.X) (S : List Leaf.Dg) : Prop := ∃ a, μ f a < n ∧ Ex (prim π B) b0.N f (b0.p f) (b0.N.fd f) [] 0 [] [] a ∧ b0.st a = S
def WinC : Prop := let P := A.real Sh sg (b0.D0.disjSum l.D0); let r := P.run ((I2 π κ hJ hK).ans ω); let D := (I2 π κ hJ hK).log ω P (b0.D0.disjSum l.D0); let B := (· ∈ D.toLeft)
  (b0.on l).Chain B (b0.Nd B) (LfC l (FamilyFormats.prim κ (· ∈ D.toRight))) ((two π hJ).fw ω.1) (.inl ·.1 ∈ r.2) r.1 ∧ ¬ (b0.on l).sys.Wit ((two π hJ).fw ω.1) B (.inl ·.1 ∈ r.2) r.1
/-- the gates of VALID tables decoded from transcripts accepted inside the log -/
def Listed (D : Finset (En2 π κ)) (g : (In × Out ⊕ FamilyFormats.St × FamilyFormats.St) × Cert) : Prop :=
  (∃ f tr a, b0.N.fmt.Acc (· ∈ D.toLeft) f (b0.N.ver b0.p f) [] tr a ∧ let w := b0.E f (b0.N.fmt.tabs (· ∈ D.toLeft) f tr) a
    b0.Valid f a w ∧ (g ∈ (b0.gates f w).map (.map .inl id) ∨ g ∈ (kg f w).map (.map .inr id))) ∨
  ∃ f tr a, l.N.fmt.Acc (· ∈ D.toRight) f (FamilyFormats.up (l.p f)) [] tr a ∧ let w := l.E f (l.N.fmt.tabs (· ∈ D.toRight) f tr) a
    l.Valid f a w ∧ g ∈ (l.gates f w).map (.map .inl id)
def EufC : Prop := let P := A.sim Sh (I2 π κ hJ hK) ω (b0.D0.disjSum l.D0); ∃ g, Listed b0 l kg (P.run sg).2 g ∧ V g ∧ g.1 ∉ (P.calls sg).map (·.1)
variable {b0 l kg V}
theorem HypW.toC {vN} {Lf : (T → Prop) → _} (H : HypW b0 l vN (fun B _ => b0.Nd B) Lf ε) : HypM b0 l vN Lf (fun f _ => b0.R.rank f) (fun B _ => NdM b0 (fun f _ => b0.R.rank f) B) ε := by
  convert H.toM using 6; exact exists_and_left
/-- accepted, no witnesses, and every valid decoded gate was issued. No property of V is used. -/
theorem gates_issued_bound {μ} (H : HypM b0 l (fun f w => (kg f w).map (·.1)) (LfC l) μ (fun B _ => NdM b0 μ B) ε) (S : Small b0 l ε) (v1 : ∀ g, b0.V g → V (.inl g.1, g.2))
    (v2 : ∀ f a w, b0.Valid f a w → ∀ g ∈ kg f w, V (.inr g.1, g.2)) {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (hQ : ∀ ω, ((A.real Sh sg (b0.D0.disjSum l.D0)).calls ((I2 π κ hJ hK).ans ω)).length ≤ Q) :
    (I2 π κ hJ hK).PrC (b0.D0.disjSum l.D0) (fun ω => WinC b0 l hJ hK sg A ω ∧ ¬ EufC b0 l hJ hK kg V sg A ω) ≤ bnd ε Q := by
  obtain ⟨u, v, hu, hv, st, bd⟩ := step2 hJ hK H.fit H.ws S
  have := S.c0.2.2.1
  have o := Ideal.bound _ hu hv st S.start (by omega) _ hQ
  refine le_trans (Ideal.PrC_mono _ fun ω m ⟨⟨a, n⟩, nf⟩ => ?_) (o.trans (bd Q))
  by_contra c; replace c := And.intro c nf
  obtain ⟨x, y, z⟩ := A.sim_real Sh sg (I2 π κ hJ hK) ω (b0.D0.disjSum l.D0)
  have is := c.2; simp only [EufC, x, y, not_exists, not_and, not_not] at is
  obtain ⟨hh, fn, lw⟩ := fnGr hJ hK (Ideal.log_gr _ ω _ _ ((Ideal.mem_con _).mp m)) (Ideal.sub_log _ _ _ _) c.1 fun g i => by
    obtain ⟨_ | _, p, q⟩ := z (.inl g.1) i; exacts [⟨_, p, q⟩, q.elim]
  refine n (fit_anchored H c.1 hh fn (fun _ f _ ⟨a, q, e, s⟩ => ?_) (fun _ ⟨f, a, e, t, s⟩ => ?_) (fun _ _ ⟨a, x⟩ => ⟨_, a, Nat.lt_succ_self _, x⟩) a)
  · obtain ⟨tr, k⟩ := e.acc (fun e m x => fn.zero e m (.inr x)) fn.law
    refine ⟨tr, a, q, k, s, fun w => ⟨fun g i => is _ (.inl ⟨f, tr, a, k, w, .inl (List.mem_map_of_mem i)⟩) (v1 g (H.nodeCert _ _ _ w g i)), List.forall_mem_map.mpr fun g i => ?_⟩⟩
    obtain ⟨_ | _, p, q⟩ := z _ (is _ (.inl ⟨f, tr, a, k, w, .inr (List.mem_map_of_mem i)⟩) (v2 _ _ _ w g i))
    exacts [q.elim, ⟨_, mem_toRight.mpr p, q⟩]
  · obtain ⟨tr, k⟩ := e.acc hK lw
    exact ⟨f, tr, a, k, t, s, fun w g i => is _ (.inr ⟨f, tr, a, k, w, List.mem_map_of_mem i⟩) (v1 g (H.leafCert _ _ _ w g i))⟩
theorem witness_extract_bound {μ} (H : HypM b0 l (fun f w => (kg f w).map (·.1)) (LfC l) μ (fun B _ => NdM b0 μ B) ε) (S : Small b0 l ε) (v1 : ∀ g, b0.V g → V (.inl g.1, g.2))
    (v2 : ∀ f a w, b0.Valid f a w → ∀ g ∈ kg f w, V (.inr g.1, g.2)) {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (hQ : ∀ ω, ((A.real Sh sg (b0.D0.disjSum l.D0)).calls ((I2 π κ hJ hK).ans ω)).length ≤ Q) :
    (I2 π κ hJ hK).PrC (b0.D0.disjSum l.D0) (WinC b0 l hJ hK sg A) ≤ bnd ε Q + (I2 π κ hJ hK).PrC (b0.D0.disjSum l.D0) (EufC b0 l hJ hK kg V sg A) :=
  le_trans (Ideal.PrC_mono _ fun _ _ w => or_iff_not_imp_right.mpr fun n => ⟨w, n⟩) ((Ideal.PrC_or _ _ _ _).trans (add_le_add_left (gates_issued_bound hJ hK sg A H S v1 v2 q0 hQ) _))
end Construct
end Build

/-! ### World J: a judge tags each object -/
/-- The members of world J. q, ql = the verifiers as run: they commit a handle (table lh; position il of the cap), draw a point, take a value and a tag.
Rows are read on the handle's vector. b0 gives formats, hashes, registry and ledger parameters. -/
structure JB (π : Par) (κ : FamilyFormats.Par) (n0 : ℕ) where
  b0 : Build π n0 Unit
  N : FamilyFormats.KFm κ
  DK : Finset (FamilyFormats.St × FamilyFormats.Cell κ)
  (α β RU : Type)
  chk : List K → RU → Prop
  q : b0.N.X → IOP (List K) (NF.Cell0 n0) (List K) α
  ql : N.X → IOP FamilyFormats.St (FamilyFormats.Cell0 κ) (List K) β
  lh : b0.N.X → ℕ
  il : N.X → ℕ
  st : α → List Leaf.Dg
  lst : β → Leaf.Dg
  tg : α → RU × Out
  tl : β → RU × Out
  Tru : N.X → β → Prop
  Valid : b0.N.X → α → List K → Prop
  ValidL : N.X → β → List K → Prop
  gates : b0.N.X ⊕ N.X → List K → List (Gt Unit)
  kg : b0.N.X → List K → List (FamilyFormats.St × FamilyFormats.St)
  vg : b0.N.X → List K → List (((b0.N.X ⊕ N.X) × D × RU) × Out)
namespace JB
variable {π : Par} {κ : FamilyFormats.Par} {n0 : ℕ} (j : JB π κ n0)
abbrev Mu := (j.b0.N.X ⊕ j.N.X) × D × j.RU
abbrev T := FamilyFormats.St × FamilyFormats.St ⊕ j.Mu × Out
/-- the virtual verifiers -/
@[reducible] noncomputable def b : Build π n0 Unit := { j.b0 with
  α := j.α × List K, W := List K, p := fun f => (j.q f).bind (.peek (j.lh f) 0 j.chk (j.tg · |>.1)), st := fun a => j.st a.1, E := fun _ _ a => a.2,
  Valid := fun f a => j.Valid f a.1, gates := fun f => j.gates (.inl f), V := fun _ => True }
@[reducible] noncomputable def l : KL κ (Gt Unit) := ⟨j.N, j.β × List K, List K, fun f => (j.ql f).bind (.peek 0 (j.il f) j.chk (j.tl · |>.1)), fun _ _ a => a.2,
  fun f a => j.Tru f a.1, fun f a => j.ValidL f a.1, fun f => j.gates (.inr f), fun a => j.lst a.1, j.DK⟩
def vN (f : j.b0.N.X) (w : List K) : List j.T := (j.kg f w).map .inl ++ (j.vg f w).map .inr
/-- the verifier as run accepts and its tag passes; no word on the handle's vector -/
def Nd (B : Log In (Cell π)) (Vt : j.T → Prop) (f : j.b0.N.X) (S : List Leaf.Dg) : Prop := ∃ tr a h, j.b0.N.fmt.Acc B f (j.b0.N.ver j.q f) [] tr a ∧ j.st a = S ∧
  (roots tr)[j.lh f]? = some h ∧ Vt (.inr ((.inl f, h, (j.tg a).1), (j.tg a).2))
def NdM (μ : j.b0.N.X → j.α → ℕ) (B : Log In (Cell π)) (Vt : j.T → Prop) (n : ℕ) (f : j.b0.N.X) (S : List Leaf.Dg) : Prop := ∃ tr a h, μ f a < n ∧
  j.b0.N.fmt.Acc B f (j.b0.N.ver j.q f) [] tr a ∧ j.st a = S ∧ (roots tr)[j.lh f]? = some h ∧ Vt (.inr ((.inl f, h, (j.tg a).1), (j.tg a).2))
def Lf (Vt : j.T → Prop) (y : Leaf.Dg) : Prop := ∀ C, FamilyFormats.Law κ C → (∀ g, Vt (.inl g) → FamilyFormats.prim κ C g) → ∃ f tr a r z, j.N.fmt.Acc C f (FamilyFormats.up (j.ql f)) [] tr a ∧ j.Tru f a ∧ j.lst a = y ∧
  (roots tr)[0]? = some r ∧ r[j.N.tq f (j.il f)]? = some z ∧ FamilyFormats.kind κ z = 1 ∧ Vt (.inr ((.inr f, FamilyFormats.d4 z (j.N.tp f (j.il f)), (j.tl a).1), (j.tl a).2))
/-- the judge tags (format, handle, point and value) on a vector that opens the handle in the log, has the value, and whose gates are all in the record -/
noncomputable def judge : Judge (Build.En2 π κ) (In × Out ⊕ FamilyFormats.St × FamilyFormats.St) j.Mu Out where
  Ev := (j.b0.N.X ⊕ j.N.X) × List K
  Tr B m e := e.1 = m.1 ∧ j.chk e.2 m.2.2 ∧ m.1.elim (fun f => j.b0.N.fmt.Opens (B <| .inl ·) f (j.lh f) m.2.1 0 e.2)
    fun f => (FamilyFormats.down κ (j.N.nb f (j.il f)) (j.N.ix f (j.il f)) (j.N.hh f (j.il f)) m.2.1).Reads (B <| .inr ·) e.2
  mono {_ _ m _} s h := ⟨h.1, h.2.1, by obtain ⟨_ | _, _⟩ := m <;> exact RP.Reads.mono (fun _ => s _) h.2.2⟩
  eg e := (j.gates e.1 e.2).map (.inl ·.1) ++ e.1.elim (fun f => (j.kg f e.2).map .inr) fun _ => []
  et e := e.1.elim (j.vg · e.2) fun _ => []
theorem norm_peek {α RU : Type} (N : NF π n0) (f l chk) (ru : α → RU) (q : IOP (List K) (NF.Cell0 n0) (List K) α) (rd b) :
    N.norm f (q.bind (.peek l 0 chk ru)) rd b = (N.norm f q rd b).bind (.peek l 0 chk ru) := by
  induction q generalizing rd b <;> simp only [IOP.bind, NF.norm, IOP.peek, *]
  congr; funext w; split <;> rfl
theorem up_peek {α RU : Type} (i chk) (ru : α → RU) (q : IOP FamilyFormats.St (FamilyFormats.Cell0 κ) (List K) α) : FamilyFormats.up (q.bind (.peek 0 i chk ru)) = (FamilyFormats.up q).bind (.peek 0 i chk ru) := by
  induction q <;> simp only [IOP.bind, FamilyFormats.up, IOP.peek, *]
  congr; funext w; split <;> rfl
variable [Fintype j.Mu] (hJ : π.J + 1 ≤ 2 ^ 40) (hK : κ.J + 1 ≤ 2 ^ 16) (A : JP Build.QyLog (Build.En2 π κ) j.Mu Out j.judge.Ev SealedCell.Led)
@[reducible] noncomputable def I3 := (Build.I2 π κ hJ hK).prod (tags j.Mu Out)
noncomputable def D0 : Finset (Build.En2 π κ ⊕ TE j.Mu Out) := (j.b0.D0.disjSum j.DK).disjSum ∅
noncomputable def game := j.judge.real Build.Sh A j.D0
variable (ω : (j.I3 hJ hK).Ω)
noncomputable def log := (j.I3 hJ hK).log ω (j.game A) j.D0
noncomputable def out := (j.game A).run ((j.I3 hJ hK).ans ω)
def Iss (g : Gt Unit) : Prop := ∃ x ∈ (j.out hJ hK A ω).2, .inl g.1 ∈ j.judge.eg x.2
def Vt : j.T → Prop := Sum.elim (FamilyFormats.prim κ (· ∈ (j.log hJ hK A ω).toLeft.toRight)) (Judge.Vt (j.log hJ hK A ω))
/-- the run ends in a chain that passes the rules -/
def Acc : Prop := let B := (· ∈ (j.log hJ hK A ω).toLeft.toLeft)
  (j.b.on j.l).Chain B (j.Nd B (j.Vt hJ hK A ω)) (j.Lf (j.Vt hJ hK A ω)) ((two π hJ).fw ω.1.1) (j.Iss hJ hK A ω) (j.out hJ hK A ω).1
def Wit : Prop := (j.b.on j.l).sys.Wit ((two π hJ).fw ω.1.1) (· ∈ (j.log hJ hK A ω).toLeft.toLeft) (j.Iss hJ hK A ω) (j.out hJ hK A ω).1
variable {j ω} {ε : ℝ}
theorem bad (F : Fit j.b.H j.b.c j.b.R.auto) (ws : ∀ f, j.b.R.WS f) (S : Build.Small j.b j.l ε) {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (hQ : ∀ ω, ((j.game A).calls ((j.I3 hJ hK).ans ω)).length ≤ Q) :
    (j.I3 hJ hK).PrC j.D0 (fun ω => Build.RbPointer j.b j.l ε (j.log hJ hK A ω).toLeft) ≤ Build.bnd ε Q := by
  obtain ⟨u, v, hu, hv, st, bd⟩ := Build.step2 hJ hK F ws S
  have : #(j.b0.D0.disjSum j.DK) ≤ 2 ^ 38 := S.c0.2.2.1
  have c : #j.D0 = #(j.b0.D0.disjSum j.DK) := card_disjSum _ _
  exact (Ideal.bound _ hu hv (st.left hu hv) (by rw [D0, toLeft_disjSum]; exact S.start) (by omega) _ hQ).trans (c ▸ bd Q)
theorem fn (m : ω ∈ (j.I3 hJ hK).con j.D0) (n : ¬ Build.RbPointer j.b j.l ε (j.log hJ hK A ω).toLeft) : (∀ e ∈ (j.log hJ hK A ω).toLeft.toLeft, (two π hJ).fw ω.1.1 e.1 = e.2) ∧
    (j.b.on j.l).sys.Fn (· ∈ (j.log hJ hK A ω).toLeft.toLeft) (j.Iss hJ hK A ω) ∧ FamilyFormats.Law κ (· ∈ (j.log hJ hK A ω).toLeft.toRight) :=
  Build.fnGr hJ hK (fun _ k => Ideal.log_gr _ ω _ _ ((Ideal.mem_con _).mp m) _ (mem_toLeft.mp k)) (fun _ k => mem_toLeft.mpr (Ideal.sub_log _ _ _ _ (inl_mem_disjSum.mpr k))) n fun g ⟨x, a, b⟩ => by
    obtain ⟨_ | _, p, q⟩ := ((j.judge.real_inv Build.Sh _ ω A j.D0).1 x a).2.1 _ b; exacts [⟨_, mem_toLeft.mpr p, q⟩, q.elim]
omit [Fintype j.Mu] in
theorem toM (H : Build.HypW j.b j.l j.vN j.Nd j.Lf ε) : Build.HypM j.b j.l j.vN j.Lf (fun f _ => j.b0.R.rank f) (j.NdM fun f _ => j.b0.R.rank f) ε := by
  convert H.toM using 6; simp only [NdM, Nd, exists_and_left]
/-- The end statement of world J, given HypM and Small: no forgery term, for unbounded parties with Q calls in all -/
theorem judge_end_bound {μ} (H : Build.HypM j.b j.l j.vN j.Lf (fun f a => μ f a.1) (j.NdM μ) ε) (S : Build.Small j.b j.l ε) {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (hQ : ∀ ω, ((j.game A).calls ((j.I3 hJ hK).ans ω)).length ≤ Q) :
    (j.I3 hJ hK).PrC j.D0 (fun ω => j.Acc hJ hK A ω ∧ ¬ j.Wit hJ hK A ω) ≤ Build.bnd ε Q + Q / 2 ^ 511 := by
  have : #(j.b0.D0.disjSum j.DK) ≤ 2 ^ 38 := S.c0.2.2.1
  have lt : 2 ^ 130 < Fintype.card Out := by rw [card_O]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have o := Ideal.bound (j.I3 hJ hK) (u := 1 / 2 ^ 511) (by positivity) le_rfl ((tags_step lt (by
    rw [Nat.cast_sub lt.le, card_O]; set_option exponentiation.threshold 600 in norm_num)).right (by positivity) le_rfl) (D0 := j.D0) (by simp [D0, Orph]) (by rw [D0, card_disjSum, card_empty]; omega) _ hQ
  simp only [zero_mul, add_zero, mul_one_div] at o
  refine le_trans (Ideal.PrC_mono _ fun ω m ⟨a, n⟩ => ?_) ((Ideal.PrC_or _ _ _ _).trans (add_le_add (bad hJ hK A H.fit H.ws S q0 hQ) o))
  by_contra c; rw [not_or] at c
  obtain ⟨hh, f, lw⟩ := fn hJ hK A m c.1
  obtain ⟨i1, i2⟩ := j.judge.real_inv Build.Sh _ ω A j.D0
  have ev : ∀ v, Judge.Vt (j.log hJ hK A ω) v → ∃ e, (v.1, e) ∈ (j.out hJ hK A ω).2 := fun y y1 => by
    obtain ⟨z, z1⟩ : ∃ z, Sum.inr ((y.1, z), none) ∈ j.log hJ hK A ω := by_contra fun q =>
      c.2 ⟨y, mem_toRight.mpr (y1.resolve_left fun r => q ⟨_, r⟩), fun r => q ⟨_, mem_toRight.mp r⟩, fun _ r => q ⟨_, mem_toRight.mp r⟩⟩
    exact (i2 _ z1).resolve_left (by simp [D0])
  refine n (Build.fit_anchored H c.1 hh f (fun _ x _ k => ?_) (fun y k => ?_) (fun _ _ ⟨t, a, h, x⟩ => ⟨_, t, a, h, Nat.lt_succ_self _, x⟩) a)
  · obtain ⟨tr, a, h, q, k, s, r, t⟩ := k
    obtain ⟨⟨_, w⟩, e⟩ := ev _ t
    obtain ⟨⟨p1, p2, p3⟩, p4, p5⟩ := i1 _ e
    cases p1
    refine ⟨tr, (a, w), q, ?_, s, fun _ => ⟨fun g i => ⟨_, e, List.mem_append_left _ (List.mem_map_of_mem i)⟩, List.forall_mem_append.mpr ⟨List.forall_mem_map.mpr fun g i => ?_, List.forall_mem_map.mpr p5⟩⟩⟩
    · have := k.bind (k := .peek (j.lh x) 0 j.chk (j.tg · |>.1)) (.read r (RP.Reads.mono (fun _ m => mem_toLeft.mpr (mem_toLeft.mpr m)) p3) (by rw [if_pos p2]; exact .ret))
      simp only [NF.ver, norm_peek]; exact this
    · obtain ⟨_ | _, p, q⟩ := p4 _ (List.mem_append_right _ (List.mem_map_of_mem i))
      exacts [q.elim, ⟨_, mem_toRight.mpr (mem_toLeft.mpr p), q⟩]
  · obtain ⟨x, tr, a, r, z, k, t, s, r1, r2, r3, v⟩ := k _ lw fun _ => id
    obtain ⟨⟨_, w⟩, e⟩ := ev _ v
    obtain ⟨⟨p1, p2, p3⟩, -, -⟩ := i1 _ e
    cases p1
    refine ⟨x, tr, (a, w), ?_, t, s, fun _ g i => ⟨_, e, List.mem_append_left _ (List.mem_map_of_mem i)⟩⟩
    rw [up_peek]
    exact k.bind (.read r1 (by simpa [FamilyFormats.KFm.rd, r2, r3, Option.filter, log, game] using RP.Reads.mono (fun _ m => mem_toRight.mpr (mem_toLeft.mpr m)) p3) (by rw [if_pos p2]; exact .ret))
end JB
/-- Wit gives the conclusions of SealedCell.main and SealedCell.no_theft: exact supply, issuance cap, covers; no theft unless a signature row holds on ISSUED calls for an unpressed message or the hash collides -/
theorem wit_main {In Out G : Type} {σ : Sig In Out} {s : System σ G} {h B Iss c} (w : s.Wit h B Iss c) : type_of% (SealedCell.main w.1 w.2) := SealedCell.main w.1 w.2
theorem wit_no_theft {In Out G : Type} {σ : Sig In Out} {s : System σ G} {h B Iss c N log att a leak} (w : s.Wit h B Iss c) :
    type_of% (SealedCell.no_theft (N := N) (log := log) (att := att) (a := a) (leak := leak) w.1 w.2) := SealedCell.no_theft w.1 w.2
theorem bnd_bits : Build.bnd (1 / 2 ^ 132) (2 ^ 127) < 1 / 2 ∧ Build.bnd (1 / 2 ^ 132) (3 * 2 ^ 126) < 1 ∧ Build.bnd (1 / 2 ^ 132) (15 * 2 ^ 108) < 1 / 2 ^ 20 := bits
#print axioms Build.witness_extract_bound
#print axioms JB.judge_end_bound
end BlakeCipher
end TowerProofs
