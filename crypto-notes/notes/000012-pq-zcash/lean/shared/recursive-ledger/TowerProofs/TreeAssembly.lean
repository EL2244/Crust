import TowerProofs.AcceptedGateListing
import TowerProofs.FingerprintLemma
import TowerProofs.TreePrograms
/-! The tree assembled: leaves, nodes of all ranks, hidden cuts, block proofs, covers, ledger. What is left as hypothesis is the structure Hyp. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.BlakeCipher
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
abbrev Gt (Cert : Type) := (In × Out) × Cert
structure Build (π : Par) (n0 : ℕ) (Cert : Type) where
  N : NF π n0
  H : HP π
  c : Cfg
  R : Regy N.X
  (α W : Type)
  /-- node verifiers (table values exact), the statement they read, extractor, lane relation, call slots -/
  p : N.X → IOP (List K) (NF.Cell0 n0) (List K) α
  st : α → List Leaf.Dg
  E : N.X → List (Tab (List K)) → α → W
  Valid : N.X → α → W → Prop
  gates : N.X → W → List (Gt Cert)
  /-- the leaf system and the item St of a statement -/
  L : Node (sig π) (Gt Cert)
  lst : L.X → Leaf.Dg
  V : Gt Cert → Prop
  nfm : Leaf.Dg → Leaf.Dg → Leaf.Dg → Leaf.Dg → OP In (Cell π) SealedCell.Mask
  T : SealedCell.Mask → Leaf.Dg
  Vf : (Gt Cert → Prop) → Leaf.Dg → Leaf.Dg → (ℕ → K) → Prop
  (alg depth : ℕ)
  par : (In → Cell π) → SealedCell.Par
  D0 : Finset (In × Cell π)
namespace Build
variable {π : Par} {n0 : ℕ} {Cert : Type} (b : Build π n0 Cert)
@[reducible] noncomputable def node : Bool → Node (sig π) (Gt Cert)
  | true => ⟨b.N.X, List D, List K, b.α, b.W, b.N.fmt, b.N.ver b.p, b.E, fun _ _ => True, b.Valid, b.gates⟩
  | false => b.L
def out : Item b.node → Fact
  | ⟨true, f, _, a⟩ => .pure (b.R.Mean b.c f (b.st a))
  | ⟨false, x, _, _⟩ => .pure fun E Q => b.c.Item E Q (b.lst x)
def rank : Item b.node → ℕ
  | ⟨true, f, _, _⟩ => b.R.rank f + 1
  | ⟨false, _, _, _⟩ => 0
@[reducible] noncomputable def sys : System (sig π) (Gt Cert) where
  t := ⟨Bool, b.node, fun z => decide (srt π z.ct = .abs), b.V, fun _ _ => True, fun _ _ _ => []⟩
  m := b.H.modes b.nfm b.T b.Vf b.alg b.depth b.par
  Γ := { kn := fun _ => "", parts := fun _ _ => [], Ax := b.c.Ax b.R.auto, r := b.c.r }
  outs it f := f = b.out it
  Hold e g := Shows π e g.1
  D0 := b.D0
  Law := Law π
  Extra := Extra π b.c b.R.auto
variable (B : Log In (Cell π))
/-- a hash was evaluated; a node's verifier accepted on S; a leaf's verifier accepted on y: all on calls of the log -/
def Is (d : String) (m : List K) (y : Leaf.Dg) : Prop := b.H.dom (d, m) ∧ (b.H.prog (d, m)).Runs (prim π B) (cvI y)
def Nd (f : b.N.X) (S : List Leaf.Dg) : Prop := ∃ a, Ex (prim π B) b.N f (b.p f) (b.N.fd f) [] 0 [] [] a ∧ b.st a = S
def Lf (y : Leaf.Dg) : Prop := ∃ x tr a, b.L.F.Acc B x (b.L.ver x) [] tr a ∧ b.L.Tru x a ∧ b.lst x = y
structure Hyp (ε : ℝ) : Prop where
  nodeRBR : ∀ f, (b.p f).Safe ε (fun T a => b.Valid f a (b.E f T a)) []
  leafRBR : ∀ x, (b.L.ver x).Safe ε (fun T a => b.L.Tru x a → b.L.Valid x a (b.L.E x T a)) []
  leafCoin : ∀ B x tr z, b.L.F.Chain B x tr z → (srt π z.ct).cl = some .fin
  nodeCert : ∀ f a w, b.Valid f a w → ∀ g ∈ b.gates f w, b.V g
  leafCert : ∀ x a w, b.L.Valid x a w → ∀ g ∈ b.L.gates x w, b.V g
  nodeRows : ∀ B Iss f a w, b.sys.Fn B Iss → b.Valid f a w → (∀ g ∈ b.gates f w, Iss g) →
    b.R.Rel b.c (b.Is B) (fun ch S => b.R.rank ch < b.R.rank f ∧ b.Nd B ch S) (b.Lf B) f (b.st a)
  leafRows : ∀ h B Iss x a w, (∀ e, B e → h e.1 = e.2) → b.sys.Fn B Iss → b.L.Valid x a w → (∀ g ∈ b.L.gates x w, Iss g) →
    b.c.Item (b.sys.m.env h Iss) (b.sys.m.Q h B) (b.lst x)
  wt : ∀ f, b.R.WT f
  ws : ∀ f, b.R.WS f
  fit : Fit b.H b.c b.R.auto
variable (Nd : b.N.X → List Leaf.Dg → Prop) (Lf : Leaf.Dg → Prop)
/-- history: an accepted node under its own FD gives intervals; they join, and shrink from the end along the headers' chain -/
inductive VHist (κ : b.N.X) : Leaf.Dg → Leaf.Dg → Prop
  | node {f fd l x} : b.R.ty f = .hist κ fd → Nd f (fd :: pairs l) → x ∈ l → VHist κ x.1 x.2
  | join {x y z} : VHist κ x y → VHist κ y z → VHist κ x z
  | back {x y p s : Leaf.Dg} : VHist κ x y → b.Is B (b.c.nm 1537) (p.l ++ s.l) y → p ≠ x → VHist κ x p
/-- covers: y is the digest of a top's statement (ts = [t]), or of such digests -/
inductive VCov (κ : b.N.X) : List ℕ → Leaf.Dg → Prop
  | node {f S ts y} : b.R.ty f = .cov κ ts → Nd f S → y ∈ S → VCov κ ts y
  | down {t u ts l y x} : VCov κ (t :: u :: ts) y → b.Is B (b.c.nm t) (flat l) y → x ∈ l → VCov κ (u :: ts) x
  | hist {x y p s d τ : Leaf.Dg} : VHist b B Nd κ x y → b.Is B (b.c.nm 1537) (p.l ++ s.l) y → b.Is B (b.c.nm 1536) (d.l ++ τ.l) s → VCov κ [b.R.rank κ] d
/-- What a validator does for an item y: check it bare, or find it in a block's list L whose (gam, Cm, product) has a top proof or lies under a cover. -/
inductive Vouch : Leaf.Dg → Prop
  | bare {y} : Lf y → Vouch y
  | block {κ L h cm kw gp g p y} : κ ∈ b.R.tops → L.length ≤ b.c.N → b.Is B b.c.ln (flat L) h → b.Is B (b.c.nm 768) (h.l ++ cm.l ++ (flat kw ++ gp)) g → b.c.φ p = b.c.fp g L →
      (((b.R.ty κ = .ct ∨ b.R.ty κ = .ck) ∧ b.R.nc κ = 1 ∧ Nd κ (g :: cm :: p :: kw)) ∨ ∃ t d, VCov b B Nd κ [t] d ∧ b.Is B (b.c.nm t) (flat (g :: cm :: p :: kw)) d) → y ∈ L → Vouch y
/-- the consensus rules, every cell fact e vouched for through its item -/
def Chain (h : In → Cell π) (Iss : Gt Cert → Prop) (s : SealedCell.Led) : Prop := Accepted b.sys.Γ (b.sys.m.env h Iss) (b.sys.m.Q h B) (b.par h)
  (fun f => ∃ e y, f = .e e ∧ b.Is B b.c.ag (SealedCell.aggM b.c.hd e) y ∧ b.Vouch B Nd Lf y) s
variable {b B} {h : In → Cell π} {Iss : Gt Cert → Prop} {ε : ℝ}
theorem run_eq {A C α : Type} {L : A × C → Prop} {g : A → C} (hh : ∀ e, L e → g e.1 = e.2) {p : OP A C α} {a} (r : p.Runs L a) : p.run g = a ∧ ∀ e ∈ p.calls g, L e := by
  induction r with
  | ret => exact ⟨rfl, nofun⟩
  | ask m _ ih => have := hh _ m; simp only at this; simp only [OP.run, OP.calls, this]; exact ⟨ih.1, List.forall_mem_cons.mpr ⟨m, ih.2⟩⟩
theorem Is.is (hh : ∀ e, B e → h e.1 = e.2) (d m y) (i : b.Is B d m y) : Cfg.Is (b.sys.m.env h Iss) (b.sys.m.Q h B) d m y :=
  have := run_eq hh ((runs_lift π).mpr (OP.runs_bind.mpr ⟨_, i.2, (.ret : OP.Runs _ (.ret (cvD (cvI y))) _)⟩)); ⟨⟨i.1, this.2⟩, this.1.symm⟩
theorem Nd.ok (f : b.sys.Fn B Iss) {x S} (n : b.Nd B x S) : ∃ k, b.sys.t.Ok B k ∧ b.rank k = b.R.rank x + 1 ∧ b.out k = .pure (b.R.Mean b.c x S) := by
  obtain ⟨a, e, rfl⟩ := n; obtain ⟨tr, t⟩ := e.acc (fun e m x => f.zero e m (.inr x)) f.law
  exact ⟨⟨true, x, tr, a⟩, ⟨t, trivial, trivial⟩, rfl, rfl⟩
theorem Lf.ok {y} (n : b.Lf B y) : ∃ k, b.sys.t.Ok B k ∧ b.rank k = 0 ∧ b.out k = .pure fun E Q => b.c.Item E Q y := by
  obtain ⟨x, tr, a, u, v, rfl⟩ := n; exact ⟨⟨false, x, tr, a⟩, ⟨u, v, trivial⟩, rfl, rfl⟩
theorem good (H : b.Hyp ε) : b.sys.GoodFrame ε b.rank where
  rbr i x := match i, x with
    | true, f => b.N.ver_safe ((H.nodeRBR f).mono le_rfl fun _ _ _ v _ => v)
    | false, x => H.leafRBR x
  sep i B x tr z c := match i, x, tr, c with
    | true, _, _, ⟨_, t, _⟩ => decide_eq_true t.abs
    | false, _, _, c => decide_eq_false fun a => by have := H.leafCoin _ _ _ _ c; rw [a] at this; cases this
  cert i := match i with
    | true => H.nodeCert
    | false => H.leafCert
  step h B Iss it w hh fn v g f e := by
    subst e
    obtain ⟨_ | _, x, tr, a⟩ := it
    · exact .sem fun _ _ => H.leafRows h B Iss x a w hh fn v g
    · refine .use (.refl fun _ => .prem) fun t => .sem fun J _ => Regy.mean_step (b.R.auto_ok H.ws) (Is.is hh) J (fun ch S k => ?_) (fun y k => ?_) (H.wt x) (H.nodeRows B Iss x a w fn v g)
      · obtain ⟨u, o, r, e⟩ := k.2.ok fn; exact (t _ ⟨u, o, r ▸ Nat.succ_lt_succ k.1, e.symm⟩).iu
      · obtain ⟨u, o, r, e⟩ := k.ok; exact (t _ ⟨u, o, r ▸ Nat.succ_pos _, e.symm⟩).iu
  ax h B Iss hh fn := ax H.fit (b.R.auto_ok H.ws) fn.col (fun e m x => fn.zero e m (.inr x)) fn.extra
end Build
end TowerProofs.BlakeCipher
namespace TowerProofs
open SealedCell
theorem Rule.bind {Γ E Q} {P P' : Fact → Prop} (k : ∀ f, P f → Rule Γ E Q P' f) {f} (r : Rule Γ E Q P f) : Rule Γ E Q P' f := by
  induction r with
  | prem m => exact k _ m
  | td t => exact .td t
  | e a b => exact .e a b
  | pack _ q ih => exact .pack ih q
  | unpack _ q m ih => exact .unpack ih q m
  | use _ _ i j => exact .use i j
  | refl _ ih => exact .refl ih
  | sem p => exact .sem p
theorem Accepted.bind {Γ E Q L} {P P' : Fact → Prop} (k : ∀ f, P f → Rule Γ E Q P' f) {s} (r : Accepted Γ E Q L P s) : Accepted Γ E Q L P' s := by
  induction r with
  | init => exact .init
  | join r => exact .join (r.bind k)
  | tx t _ o a b ih => exact .tx t ih ⟨o.c1, o.c2, fun d m => (o.c3 d m).bind k, o.tok, o.q⟩ a fun y m => (b y m).bind k
  | openOnly _ _ _ a ih => exact .openOnly _ _ ih a
  | close _ _ _ _ _ a b c d e f ih => exact .close _ _ _ _ ih a b c d e f
end TowerProofs
namespace TowerProofs.BlakeCipher.Build
open TowerField Rows
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
variable {π : Par} {n0 : ℕ} {Cert : Type} {b : Build π n0 Cert} {B : Log In (Cell π)} {h : In → Cell π} {Iss : Gt Cert → Prop} {ε : ℝ}
theorem Chain.rule (hh : ∀ e, B e → h e.1 = e.2) {Nd Lf s} (c : b.Chain B Nd Lf h Iss s) (Y : b.c.AxK b.R.auto (b.sys.m.env h Iss) (b.sys.m.Q h B)) {P : Fact → Prop} (hN : ∀ f S, Nd f S → P (.pure (b.R.Mean b.c f S)))
    (hL : ∀ y, Lf y → P (.pure fun E Q => b.c.Item E Q y)) : Accepted b.sys.Γ (b.sys.m.env h Iss) (b.sys.m.Q h B) (b.par h) P s := Accepted.bind (r := c) <| by
  rintro _ ⟨e, y, rfl, i, v⟩
  refine .use (P := fun E Q => SealedCell.ObjE E Q b.c.r e) (.use (.refl fun _ => .prem) fun t => .sem fun J X => Cfg.Item.fact J ?_ (i.is hh)) fun o => ?_
  · have nd : ∀ {f S}, Nd f S → b.R.Mean b.c f S _ _ := fun k => (t _ (hN _ _ k)).iu
    have hv : ∀ {κ x y}, VHist b B Nd κ x y → Relation.TransGen (b.c.HStep b.R.auto (b.sys.m.env h Iss) (b.sys.m.Q h B) (b.R.st κ) (b.R.rank κ)) x y := fun k => by
      induction k with
      | node a k m => have := nd k; rw [Regy.Mean, a] at this; obtain ⟨_, _, q, w⟩ := this; obtain ⟨rfl, q'⟩ := List.cons.inj q; cases pairs_inj q'; exact w rfl _ m
      | join _ _ i j => exact i.trans j
      | back _ a n ih => exact (Cfg.hist_back J ih (a.is hh)).1.resolve_left n
    have cv : ∀ {κ ts y}, VCov b B Nd κ ts y → b.c.Cov b.R.auto (b.sys.m.env h Iss) (b.sys.m.Q h B) (b.R.st κ) ts y := fun k => by
      induction k with
      | node a k m => have := nd k; rw [Regy.Mean, a] at this; exact this _ m
      | down _ a m ih => exact ih.down J (a.is hh) _ m
      | hist k a e => exact (Cfg.hist_back J (hv k) (a.is hh)).2 _ _ (e.is hh)
    cases v with
    | bare k => exact (t _ (hL _ k)).iu
    | block a1 a2 a3 a4 a5 a6 a7 =>
      refine Cfg.block X Y (mem_image_of_mem _ a1) a2 (a3.is hh) (a4.is hh) a5 ?_ _ a7
      rcases a6 with ⟨a, n, k⟩ | ⟨_, _, a, k⟩
      · exact (nd k).top a n
      · exact (cv a).top J (k.is hh)
  · rcases o with ⟨_, _, u, v, rfl⟩ | o
    exacts [.e u v, .td o]
theorem Chain.accepts (hψ : b.c.ψ = none) (hh : ∀ e, B e → h e.1 = e.2) {s} (c : b.Chain B (b.Nd B) (b.Lf B) h Iss s) : b.sys.AcceptsCalls h B Iss s := fun fn =>
  c.rule hh (fun _ _ _ _ _ _ _ _ _ _ e => by cases hψ.symm.trans e) (fun _ _ k => have ⟨u, o, _, e⟩ := k.ok fn; ⟨u, o, e.symm⟩) fun _ k => have ⟨u, o, _, e⟩ := k.ok; ⟨u, o, e.symm⟩
theorem bad_dens (e0 : 0 ≤ ε) (B x) : (#{y | b.sys.Bad ε B (x, y)} : ℝ) ≤ (ε + ((#π.C0 + 1) / 2 ^ 256 + #b.R.auto.tops * b.c.N / 2 ^ 256)) * Fintype.card (Cell π) := by
  convert System.bad_density (s := b.sys) e0 (fun x => by convert zero_density x; rfl) (fun B x => by convert extra_density B x) B x
theorem bad_cl (lc : ∀ B x tr z, b.L.F.Chain B x tr z → (srt π z.ct).cl = some .fin) : ∀ B e, b.sys.Bad ε B e → (srt π e.1.ct).cl ≠ none :=
    fun B e x => x.elim (fun ⟨_, u, t, c, _⟩ => by
      by_cases a : srt π e.1.ct = .abs
      · rw [a]; nofun
      · have : ∀ i, i = false → ∀ u t, (b.node i).F.Chain B u t e.1 → (srt π e.1.ct).cl = some .fin := by rintro _ rfl; exact fun _ _ => lc _ _ _ _
        rw [this _ (decide_eq_false a) u t c]; nofun) fun z => z.elim zero_cl extra_cl
theorem step' (hJ : π.J + 1 ≤ 2 ^ 40) (lc : ∀ B x tr z, b.L.F.Chain B x tr z → (srt π z.ct).cl = some .fin) (he : 1 / 2 ^ 168 ≤ ε) :
    (ideal π hJ).Step ((sig π).Rb (b.sys.Bad ε)) (2 ^ 130) (ρ ^ 2 * (ε + ((#π.C0 + 1) / 2 ^ 256 + #b.R.auto.tops * b.c.N / 2 ^ 256) + 2 / 2 ^ 256)) (ρ ^ 2 * (3 / 2 ^ 256)) :=
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  step π hJ (Bad := b.sys.Bad ε) (ε := ε + ((#π.C0 + 1) / 2 ^ 256 + #b.R.auto.tops * b.c.N / 2 ^ 256)) (he.trans (le_add_of_nonneg_right (by positivity)))
    (fun B x => by convert System.bad_density (s := b.sys) e0 (fun x => by convert zero_density x; rfl) (fun B x => by convert extra_density B x) B x)
    (bad_cl lc)
variable (b) (hJ : π.J + 1 ≤ 2 ^ 40) (sg : In × Out → Cert) (A : CP (In ⊕ (D × D) × Out) (In × Cell π) (In × Out) Cert SealedCell.Led)
/-- the run ends in a chain that passes the rules and has no witnesses -/
def Win (ω : (ideal π hJ).Ω) : Prop := let r := (A.real (Shows π) sg b.D0).run ((ideal π hJ).ans ω); let B := (· ∈ (ideal π hJ).log ω (A.real (Shows π) sg b.D0) b.D0)
  b.Chain B (b.Nd B) (b.Lf B) ((two π hJ).fw ω) (·.1 ∈ r.2) r.1 ∧ ¬ b.sys.Wit ((two π hJ).fw ω) B (·.1 ∈ r.2) r.1
/-- The theorem for the tree. No factor for ranks, formats, proofs or rounds. -/
theorem theorem_tree (H : b.Hyp ε) (hψ : b.c.ψ = none) (he : 1 / 2 ^ 168 ≤ ε) (h0 : ¬ (sig π).Rb (b.sys.Bad ε) b.D0) (c0 : #π.C0 ≤ 2 ^ 40) (d0 : #b.D0 ≤ 2 ^ 38) (p0 : #b.R.auto.tops * b.c.N ≤ 2 ^ 56)
    {Q : ℕ} (q0 : Q ≤ 2 ^ 129) (hQ : ∀ ω, ((A.real (Shows π) sg b.D0).calls ((ideal π hJ).ans ω)).length ≤ Q) :
    (ideal π hJ).PrC b.D0 (b.Win hJ sg A) ≤ ρ ^ 2 * (Q * (ε + 1 / 2 ^ 200 + 1 / 2 ^ 215) + 3 / 2 * Q ^ 2 / 2 ^ 256) + (ideal π hJ).PrC b.D0 (b.sys.EUFSim (Shows π) sg (ideal π hJ) A) := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  have r0 := zero_le_one.trans rho1
  have st := step' hJ H.leafCoin he
  refine le_trans ((ideal π hJ).PrC_mono fun ω m w => ⟨w.1.accepts hψ ((ideal π hJ).log_gr ω _ _ ((Ideal.mem_con _).mp m)), w.2⟩)
    ((System.ledgerHold (s := b.sys) _ _ A (fun _ _ => id) (fun _ _ h => h) (fun _ _ h => law π hJ h) (good H) (by positivity) (by positivity) st h0 (show #b.D0 + Q ≤ _ by omega) hQ).trans (add_le_add_left ?_ _))
  have a : (#π.C0 : ℝ) ≤ 2 ^ 40 := by exact_mod_cast c0
  have d : (#b.D0 : ℝ) ≤ 2 ^ 38 := by exact_mod_cast d0
  have p : (#b.R.auto.tops * b.c.N : ℝ) ≤ 2 ^ 56 := by exact_mod_cast p0
  have : (#π.C0 + 1) / 2 ^ 256 + #b.R.auto.tops * b.c.N / 2 ^ 256 + 2 / 2 ^ 256 + 3 / 2 ^ 256 * #b.D0 ≤ (1 / 2 ^ 200 + 1 / 2 ^ 215 : ℝ) := by linarith
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) Q)) (pow_nonneg r0 2)
  show (Q : ℝ) * (_ + _ * #b.D0) + _ ≤ _
  linarith
#print axioms theorem_tree
end TowerProofs.BlakeCipher.Build
