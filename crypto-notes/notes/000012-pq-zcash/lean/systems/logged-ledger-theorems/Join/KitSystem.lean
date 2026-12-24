import Join.SevenRoundLeaf
import MainLines.Statements
/-! A system built from data: leaves run the seven-round protocol, nodes run the six rounds, Read's counts come
from α. Sys.OK follows from sizes, uniform coins, encodings, two table hypotheses and Wt, which follows from native rules. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys TapeTheorems.NodeRounds.Sys
variable (C : Car) (F B K' : Type) [Field F] [Field B] [Field K'] [Algebra F B] [Algebra F C.K] [Algebra B C.K]
  [Algebra B K'] [Fintype B] [Fintype K']

/-- A node type with words of k1 + 1 rows and k2 + 1 columns. The header fixes the layout co, U, pk; N0 gives the rest. -/
structure Node (k1 k2 : ℕ) where
  (J I1 I2 A2 E σ Q : Type)
  [fJ : Fintype J] [f1 : Fintype I1] [f2 : Fintype I2] [n1 : Nonempty I1] [n2 : Nonempty I2] [fA : Fintype A2]
  [fE : Fintype E] [fσ : Fintype σ] [fQ : Fintype Q] [nQ : Nonempty Q]
  N0 : TapeTheorems.NodeRounds.Sys F B C.K J (I1 × I2) (Fin (k1 + 1)) A2 (Fin (k2 + 1)) E σ Q
  co : C.Hd → Fin N0.cb → Fin (k1 + 1) → A2 → (I1 × I2) × J → C.K
  U : C.Hd → Fin N0.cb → E → Fin (k1 + 1) → A2 → Fin N0.k → C.K
  pk : C.Hd → Fin N0.cb → A2 → Fin N0.k → Fin (k2 + 1) → C.K
  sl : C.Sl → Fin N0.cb
  ix : N0.Dom → ℕ
  col : C.Sym → I1 × I2 → B
  c1 : C.Chal → Fin (N0.r + 1) → (I1 → K') × (I2 → K')
  c2 : C.Chal → (σ → C.K) × (Fin (k1 + 1) → C.K) × (Fin (k2 + 1) → C.K)
  c3 : C.Chal → C.K × C.K
  c4 : C.Chal → C.K
  c5 : C.Chal → N0.Th × C.K × C.K
  c6 : C.Chal → ∀ q, N0.St q
  m2 : C.Msg → K'[X]
  (mP mP' m4 mJ : C.Msg → C.Sl → C.K[X])
  mv : C.Msg → Fin N0.cb → Fin N0.k → C.K
  m6 : C.Msg → B[X]
  Γ : C.Hd → C.Sl → List C.Rec → N0.Gam
  y : C.Hd → C.Sl → C.Port → E → C.K
attribute [instance] Node.fJ Node.f1 Node.f2 Node.n1 Node.n2 Node.fA Node.fE Node.fσ Node.fQ Node.nQ
namespace Node
variable {C F B K'} {k1 k2 : ℕ} (Y : Node C F B K' k1 k2)
abbrev N (hd : C.Hd) := {Y.N0 with co := Y.co hd, U := Y.U hd, pk := Y.pk hd}
abbrev six (ev : C.Cl → C.Sl → C.K) : Six C F B K' Y.J Y.I1 Y.I2 (Fin (k1 + 1)) Y.A2 (Fin (k2 + 1)) Y.E Y.σ Y.Q :=
  ⟨Y.N, fun _ => Y.sl, fun _ => Y.ix, Y.col, fun _ => Y.c1, Y.c2, Y.c3, Y.c4, fun _ => Y.c5, fun _ => Y.c6, Y.m2, Y.mP, Y.mP',
    Y.m4, Y.mJ, fun _ => Y.mv, Y.m6, ev, Y.Γ, Y.y⟩
/-- The verifier at slot c: formats and checks the six rounds. -/
def acc (ev : C.Cl → C.Sl → C.K) (hd : C.Hd) (f : ℕ → C.Sym) (c : C.Sl) (nv : C.K) : C.T → List C.Step → C.Chal → Prop
  | .next (.next (.next (.next (.next (.first q _) m1) m2) m3) m4) m5, [e4, e3, e2, e1, e0] => fun ρ =>
    (Y.N hd).Accept (Y.sl c) (Y.y hd c q) nv (fun i p => Y.col (f (Y.ix p)) i) (psi (Y.c1 e0.ρ)) (Y.m2 m1) (Y.c2 e1.ρ)
      (Y.mP m2 c) (Y.mP' m2 c) (ev e2.cl c) (Y.c3 e2.ρ) (Y.m4 m3 c) (Y.c4 e3.ρ) (Y.mv m4) (Y.mJ m4 c) (Y.c5 e4.ρ) (Y.m6 m5) (Y.c6 ρ)
  | _, _ => fun _ => False
/-- The correct native value. -/
noncomputable def nat (hd : C.Hd) (c : C.Sl) (R : List C.Rec) : List C.Step → C.K
  | [_, e4, e3, e2, e1, _] => ((Y.N hd).Gh ((Y.N hd).G2 (Y.Γ hd c R) (Y.c2 e1.ρ).1 (Y.c3 e2.ρ).1 (Y.c4 e3.ρ))).eval (Y.c5 e4.ρ).2.2
  | _ => 0
noncomputable def pos (ρ : C.Chal) : Finset ℕ := univ.image fun q => Y.ix (Y.c6 ρ q)
noncomputable def e1 : ℝ :=
  (2 / Fintype.card K') ^ (Y.N0.r + 1) * (#Y.N0.Dom).choose (Y.N0.k + 2 * Y.N0.r + 1) / (Y.N0.Θ - Y.N0.r).choose (Y.N0.k + Y.N0.r)
theorem acc_local {ev hd f f' c nv τ l ρ} (h : ∀ p ∈ Y.pos ρ, f p = f' p) (a : Y.acc ev hd f c nv τ l ρ) :
    Y.acc ev hd f' c nv τ l ρ := by
  unfold acc at a ⊢
  split at a
  · refine {a with c6 := fun q => ?_}
    have := a.c6 q
    simp only [NodeRounds.Sys.Fit] at this ⊢
    rwa [h _ (mem_image_of_mem _ (mem_univ q))] at this
  · exact a.elim
end Node

/-- A leaf type: the seven-round protocol, and how rows are read as a witness. -/
structure Tip extends Seven C F B C.K where
  wit : C.Hd → toSeven.Rows → C.Wit
  /-- the e of the leaf condition -/
  er : ℕ
/-- What the system reads of a leaf protocol, and of a node protocol. -/
structure Lf where
  (last t v e : ℕ)
  pos : C.Chal → Finset ℕ
  acc : C.Hd → (ℕ → C.Sym) → C.T → List C.Step → C.Chal → Prop
  bad : (ℕ → ℝ) → C.Hd → (ℕ → C.Sym) → C.T → List C.Step → C.Chal → Prop
  dec : C.Hd → List (ℕ × C.Sym) → C.T → List C.Step → C.Wit
structure Nd (k1 k2 : ℕ) where
  (last t : ℕ)
  pos : C.Chal → Finset ℕ
  acc : (C.Cl → C.Sl → C.K) → C.Hd → (ℕ → C.Sym) → C.Sl → C.K → C.T → List C.Step → C.Chal → Prop
  nat : C.Hd → C.Sl → List C.Rec → List C.Step → C.K
  bad : (C.Cl → C.Sl → C.K) → C.Hd → (ℕ → C.Sym) → C.Cl → C.Sl → List C.Rec → C.T → List C.Step → C.Chal → Prop
  pt : C.Sl → C.Chal → (Fin (k1 + 1) → C.K) × (Fin (k2 + 1) → C.K)
  Om : (C.Cl → C.Sl → C.K) → C.Hd → (ℕ → C.Sym) → C.Sl → C.T → List C.Step → Fin (k1 + 1) → Fin (k2 + 1) → C.K
  rest : C.Sl → C.Chal → C.Chal
  side : C.Hd → (ℕ → C.Sym) → C.Sl → C.T → List C.Step → C.Chal → C.K
/-- A fixed point of the fibre of f through a. -/
noncomputable def canon {α β : Type} [Nonempty α] (f : α → β) (a : α) : α := Function.invFun f (f a)
theorem canon_eq {α β : Type} [Nonempty α] (f : α → β) (a : α) : f (canon f a) = f a := Function.invFun_eq ⟨a, rfl⟩
theorem canon_pt {α β γ : Type} [Fintype α] [Nonempty α] {μ : Law α} {f : α → β} {g : α → γ} {p p' : γ}
    (h : ∀ r, μ.P (fun a => g a = p ∧ f a = r) = μ.P fun a => g a = p' ∧ f a = r) (q) :
    μ.P (fun a => g a = p ∧ canon f a = q) = μ.P fun a => g a = p' ∧ canon f a = q := by
  by_cases e : canon f q = q
  · have : ∀ a, canon f a = q ↔ f a = f q := fun a => ⟨fun x => x ▸ (canon_eq f a).symm, fun x => by rwa [canon, x]⟩
    simp only [this, h]
  · have : ∀ a, ¬ canon f a = q := fun a x => e (x ▸ congrArg (Function.invFun f) (canon_eq f a))
    simp only [this, and_false]
variable {C F B K'} in
noncomputable abbrev Tip.lf (Z : Tip C F B) : Lf C :=
  ⟨6, Z.t, ClaimLayer.Delta (Z.μ * Z.k₀) Z.p Z.e + 2 * Z.er, Z.er, Z.pos, Z.acc, Z.bad, fun hd ps τ l => Z.wit hd (Z.dec hd ps τ l)⟩
variable {C F B K'} in
noncomputable abbrev Node.nd {k1 k2} (Y : Node C F B K' k1 k2) : Nd C k1 k2 :=
  ⟨5, Fintype.card Y.Q, Y.pos, Y.acc, Y.nat, fun ev => (Y.six ev).bad, fun _ ρ => (Y.c2 ρ).2, fun ev => (Y.six ev).Om,
    fun _ _ => default, 0⟩

/-- The data. -/
structure Kit where
  /-- rd gives the shape k1, k2 of words, rl the points of Read; the counts ν are computed from α and the shares sh -/
  rd : C.Ty → RP C.K
  rl : C.Ty → C.Hd → C.Sl → RP C.K
  sh : C.Ty → C.Hd → C.Sl → ℝ × ℝ × ℝ
  kind : ∀ id, Lf C ⊕ Nd C (rd id).k1 (rd id).k2
  (ℓ depth : C.Ty → ℕ)
  slots : C.Ty → Finset C.Sl
  pick : C.Ty → (C.Sl → C.NV) → C.Sl
  types : C.Ty → C.Hd → C.Sl → List C.Ty
  allowed : C.Ty → C.Hd → Prop
  rule : C.Ty → C.Hd → C.Sl → List C.Rec → Prop
  /-- further tests of Check that open no column -/
  fmt : C.Ty → C.Hd → C.T → List C.Step → C.Cl → (C.Sl → C.NV) → C.Chal → Prop
  nm : C.Hd → C.Sl → C.Link
  b : C.Ty → ℕ → ℕ
  law : C.Ty → ℕ → Law C.Chal
  h : C.Str → C.Hash
  encLeaf : C.Ty → C.Salt × C.Sym → C.Str
  encNode : C.Ty → ℕ → C.Hash × C.Hash → C.Str
  cap : C.Ty → C.Root → ℕ → C.Hash
  D : C.Ty → ℕ → C.T → C.Dig
  ε : C.Ty → ℕ → ℝ
  Rel : C.Ty → C.Hd → C.Port → C.Wit → Prop
  w0 : C.Wit
  emb : ∀ id, (rd id).par.Mat → C.Word
  en : C.K → C.NV
  ev : C.Cl → C.Sl → C.K
  slice : C.Ty → C.Hd → C.Sl → List C.Rec → ℕ → C.Word → C.Body
  φ : C.Ty → C.Hd → C.Sl → List C.Rec → C.Port → C.Word → Prop
  (α Ψ : C.Ty → C.Hd → C.Sl → ℝ)
  (wb W W' : ℝ)

/-- ν = max(6, ⌈0.84 ϖ / a⌉ + 3). -/
noncomputable def nu (l k : ℕ) (a : ℝ) : ℕ := max 6 (⌈0.84 * RP.β l k / a⌉₊ + 3)
theorem nu_le (l k : ℕ) {a : ℝ} (a0 : 0 < a) : 0.84 * RP.β l k / ((nu l k a : ℝ) - 3) ≤ a := by
  have h1 : (6 : ℝ) ≤ nu l k a := by exact_mod_cast le_max_left _ _
  have h2 : (⌈0.84 * RP.β l k / a⌉₊ + 3 : ℝ) ≤ nu l k a := by exact_mod_cast le_max_right _ _
  have h3 := Nat.le_ceil (0.84 * RP.β l k / a)
  rw [div_le_iff₀ (by linarith), mul_comm a, ← div_le_iff₀ a0]; linarith

namespace Kit
variable {C F B K'} (R : Kit C)
def leaf (id : C.Ty) : Prop := (R.kind id).isLeft = true
noncomputable abbrev rp (id : C.Ty) (hd : C.Hd) (c : C.Sl) : RP C.K :=
  let r := R.rl id hd c; let s := R.sh id hd c; let a := R.α id hd c; let k1 := (R.rd id).k1; let k2 := (R.rd id).k2
  ⟨k1, k2, r.l1, r.l2, r.l3, nu r.l1 (k1 + 1) (s.1 * a), nu r.l2 (k2 + 1) (s.2.1 * a), nu r.l3 ((k1 + 1) * (k2 + 1)) (s.2.2 * a),
    r.z1, r.z2, r.z3⟩
noncomputable def dn : C.NV → C.K := Function.invFun R.en
/-- The system. -/
noncomputable abbrev sys : Sys where
  toCar := C
  leaf := R.leaf
  last id := (R.kind id).elim (·.last) (·.last)
  ℓ := R.ℓ
  t id := (R.kind id).elim (·.t) (·.t)
  io _ := 1
  v id := (R.kind id).elim (·.v) fun _ => 1
  e id := (R.kind id).elim (·.e) fun _ => 0
  depth := R.depth
  slots := R.slots
  pick := R.pick
  types := R.types
  allowed := R.allowed
  rule := R.rule
  nm := R.nm
  b := R.b
  law := R.law
  pos id := (R.kind id).elim (·.pos) (·.pos)
  V p nv ρ := R.fmt p.id p.hd p.τ p.past p.cl nv ρ ∧ (R.kind p.id).elim (fun Z => Z.acc p.hd p.f p.τ p.past ρ)
    fun Y => ∀ c ∈ R.slots p.id, Y.acc R.ev p.hd p.f c (R.dn (nv c)) p.τ p.past ρ
  Nat id hd c L l := R.en ((R.kind id).elim (fun _ => 0) fun Y => Y.nat hd c L l)
  h := R.h
  encLeaf := R.encLeaf
  encNode := R.encNode
  cap := R.cap
  D := R.D
  ε := R.ε
  B p c L := (R.kind p.id).elim (fun Z => Z.bad (R.ε p.id) p.hd p.f p.τ p.past)
    fun Y => Y.bad R.ev p.hd p.f p.cl c L p.τ p.past
  Rel := R.Rel
  Dec id hd τ l _ ps := (R.kind id).elim (fun Z => Z.dec hd ps τ l) fun _ => R.w0
  rp := R.rp
  pt id _ c ρ := (R.kind id).elim (fun _ => 0) fun Y => Y.pt c ρ
  rest id _ c ρ := (R.kind id).elim (fun _ => default) fun Y => Y.rest c ρ
  side p c _ ρ := (R.kind p.id).elim (fun _ => 0) fun Y => Y.side p.hd p.f c p.τ p.past ρ
  mat id _ _ := Function.invFun (R.emb id)
  emb id _ _ := R.emb id
  ev := R.ev
  Ω p c _ := R.emb p.id ((R.kind p.id).elim (fun _ => 0) fun Y z => Y.Om R.ev p.hd p.f c p.τ p.past z.1 z.2)
  slice := R.slice
  φ := R.φ
  α := R.α
  wn id hd c := (1 + R.α id hd c) * (1 + R.Ψ id hd c)
  wb := R.wb
  W := R.W
  W' := R.W'

/-- The fields of Sys.OK at one type. -/
structure TyOK (id : C.Ty) : Prop where
  last : 1 < R.sys.last id
  pos : ∀ ρ, (R.sys.pos id ρ).Nonempty ∧ R.sys.pos id ρ ⊆ range (R.ℓ id) ∧ #(R.sys.pos id ρ) ≤ R.sys.t id
  loc : ∀ r b f f', r.id = id → (∀ p ∈ R.sys.rpos r, f p = f' p) → R.sys.Accepts r b f → R.sys.Accepts r b f'
  small : ∀ (p : C.Pre) c L, p.id = id → (R.law p.id p.past.length).P (R.sys.B p c L) ≤ R.ε p.id p.past.length
  ε0 : ∀ i, 0 ≤ R.ε id i
  ev : R.sys.e id < R.sys.v id
  leaf : R.leaf id → 1 + (R.sys.v id : ℝ) / (R.sys.e id + 1) ≤ R.wb ∧
    (∀ A, #A < R.sys.v id → (R.law id (R.sys.last id)).P (fun ρ => R.sys.pos id ρ ⊆ A) ≤ R.ε id (R.sys.last id)) ∧
    let S := R.sys; ∀ r b f c, r.id = id → S.NoBad r b f c [] (S.last r.id) → S.ε r.id (S.last r.id) <
      (S.law r.id (S.last r.id)).P (fun ρ => ∃ nv, S.V (r.pre (b.τ (S.last r.id)) f (S.last r.id)) nv ρ) →
      ∀ ps : List (ℕ × S.Sym), (ps.map (·.1)).Nodup → ps.length = S.v r.id →
      ps.countP (fun x => ¬ S.Clean (r.pre (b.τ (S.last r.id)) f (S.last r.id)) x) ≤ S.e r.id →
      S.Rel r.id r.hd b.y (S.Dec r.id r.hd (b.τ (S.last r.id)) (r.past (S.last r.id)) (r.st (S.last r.id)).cl ps)
  node : ¬ R.leaf id → let S := R.sys
    (∀ hd c p p' q, (S.law id 1).P (fun ρ => S.pt id hd c ρ = p ∧ S.rest id hd c ρ = q) =
      (S.law id 1).P fun ρ => S.pt id hd c ρ = p' ∧ S.rest id hd c ρ = q) ∧
    (∀ (p : S.Pre) c L, p.id = id → ∃ u : S.Chal → _ → S.K, ∀ ρ,
      S.side p c L ρ = ∑ i, (S.pt p.id p.hd c ρ).1 i * u (S.rest p.id p.hd c ρ) i) ∧
    ∀ r b f c L, r.id = id → c ∈ S.slots r.id → L.map (·.id) = S.types r.id r.hd c → S.Accepts r b f →
      r.nv c = S.Nat r.id r.hd c L (r.past (S.last r.id + 1)) → S.NoBad r b f c L (S.last r.id + 1) →
      let Ω := S.Ω (r.pre (b.τ (S.io r.id)) f (S.io r.id)) c L
      S.Valid r.id r.hd c L b.y Ω ∧ S.ev (r.st (S.io r.id + 1)).cl c = S.eval r.id r.hd c Ω (r.st (S.io r.id)).ρ +
        S.side (r.pre (b.τ (S.io r.id)) f (S.io r.id)) c L (r.st (S.io r.id)).ρ
/-- What a leaf type that runs the seven-round protocol must meet. -/
structure LeafOK (id : C.Ty) (Z : Tip C F B) : Prop where
  kind : R.kind id = .inl Z.lf
  /-- The soundness of the seven-round protocol (Seven.At.sound gives it at a certified row) -/
  sound : Z.Sound (R.ε id)
  coins : Z.Coins (R.law id)
  t0 : 0 < Z.t
  ix : Set.InjOn Z.ix (univ.map Z.pt : Finset B) ∧ ∀ z, Z.ix (Z.pt z) < R.ℓ id
  e : ClaimLayer.Delta (Z.μ * Z.k₀) Z.p Z.e + 2 * Z.er ≤ Z.As
  wb : 1 + (ClaimLayer.Delta (Z.μ * Z.k₀) Z.p Z.e + 2 * Z.er : ℕ) / (Z.er + 1 : ℝ) ≤ R.wb
  /-- tables: solutions of the equations give witnesses -/
  rows : ∀ hd q w, (Z.n hd q).Wit w → R.Rel id hd q (Z.wit hd w)
/-- What a node type must meet. -/
structure NodeOK (id : C.Ty) (Y : Node C F B K' (R.rd id).k1 (R.rd id).k2) : Prop where
  kind : R.kind id = .inr Y.nd
  emb_inj : Function.Injective (R.emb id)
  en_inj : Function.Injective R.en
  ok : Y.N0.OK ∧ 1 ≤ Y.N0.r
  coins : Unif (R.law id 0) Y.c1 ∧ Unif (R.law id 1) Y.c2 ∧ Unif (R.law id 2) Y.c3 ∧ Unif (R.law id 3) Y.c4 ∧
    Unif (R.law id 4) Y.c5 ∧ Unif (R.law id 5) Y.c6
  eps : Y.e1 ≤ R.ε id 0 ∧ (3 : ℕ) / Fintype.card C.K ≤ R.ε id 1 ∧ Y.N0.e3 ≤ R.ε id 2 ∧ Y.N0.e4 ≤ R.ε id 3 ∧
    Y.N0.e5 ≤ R.ε id 4 ∧ Y.N0.e6 ≤ R.ε id 5
  ε0 : ∀ i, 0 ≤ R.ε id i
  ix : ∀ z, Y.ix z < R.ℓ id
  /-- tables: bit solutions have valid words -/
  rows : ∀ hd c L q W, c ∈ R.slots id → L.map (·.id) = R.types id hd c →
    (Y.N hd).Eqs W (Y.sl c) (Y.Γ hd c L) (Y.y hd c q) →
    R.sys.Valid id hd c L q (R.emb id fun z => (Y.N hd).word W (Y.sl c) z.1 z.2)
/-- The weights. -/
structure Wt : Prop where
  α0 : ∀ id hd c, 0 ≤ R.α id hd c ∧ ∀ L, R.rule id hd c L → 0 < R.α id hd c
  weights : R.sys.Weights R.Ψ
  wb : ∀ id hd c, ¬ R.leaf id → R.allowed id hd → R.sys.wn id hd c ≤ R.wb
structure OK : Prop where
  /-- from LeafOK.ty, ApprOK.ty, NodeOK.ty -/
  types : ∀ id, R.TyOK id
  leaf_inj : ∀ id, Function.Injective (R.encLeaf id)
  node_inj : ∀ id k, Function.Injective (R.encNode id k)
  emb_inj : ∀ id, Function.Injective (R.emb id)
  two : (2 : C.K) = 0
  rd : ∀ id hd c, let r := R.rp id hd c; Function.Injective r.z1 ∧ Function.Injective r.z2 ∧ Function.Injective r.z3 ∧
    r.k1 + 1 ≤ r.l1 ∧ r.k2 + 1 ≤ r.l2 ∧ (r.k1 + 1) * (r.k2 + 1) ≤ r.l3
  sh : ∀ id hd c, let s := R.sh id hd c; 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2 ∧ s.1 + s.2.1 + s.2.2 ≤ 1
  wt : R.Wt
  (W0 : 0 < R.W) (W0' : 0 < R.W')

variable {R} {id : C.Ty}
theorem LeafOK.seven {Z : Tip C F B} (h : R.LeafOK id Z) : Seven.Leaf (S := R.sys) Z.toSeven id Z.wit where
  sound := h.sound
  last := by simp only [h.kind, Sum.elim_inl]
  coins := h.coins
  bad p c L e := by subst e; simp only [h.kind, Sum.elim_inl]
  V p nv ρ e v := by subst e; simpa only [h.kind, Sum.elim_inl] using v.2
  ix := h.ix.1
  pos := by simp only [h.kind, Sum.elim_inl]
  v := by simpa only [h.kind, Sum.elim_inl, le_refl, and_true] using h.e
  Dec _ _ _ _ _ := by simp only [h.kind, Sum.elim_inl]
  EQ := h.rows
theorem inst {α β : Type} [Fintype α] {i i' : Fintype β} {μ : Law α} {c : α → β} (u : @Unif _ _ _ i μ c) :
    @Unif _ _ _ i' μ c := Subsingleton.elim i i' ▸ u
theorem NodeOK.six {Y : Node C F B K' _ _} (h : R.NodeOK id Y) : Six.OK (S := R.sys) (Y.six R.ev) id where
  ok _ := ⟨{h.ok.1 with}, h.ok.2⟩
  last := by simp only [h.kind, Sum.elim_inr]
  unif _ := ⟨inst h.coins.1, inst h.coins.2.1, inst h.coins.2.2.1, inst h.coins.2.2.2.1, inst h.coins.2.2.2.2.1,
    inst h.coins.2.2.2.2.2⟩
  eps _ := h.eps
  ε0 := h.ε0
  bad p c L e := by subst e; simp only [h.kind, Sum.elim_inr]
theorem NodeOK.node {Y : Node C F B K' _ _} (h : R.NodeOK id Y) :
    Six.Node (S := R.sys) (Y.six R.ev) id R.dn fun _ _ w => R.emb id fun z => w z.1 z.2 where
  io := rfl
  ev := rfl
  V r b f c e hc a := by
    subst e
    have := a.2
    simp only [Rec.pre, h.kind, Sum.elim_inr] at this
    have := this c hc
    simp only [Body.τ, Rec.past, Node.acc] at this
    exact this
  nat r c L := by
    simp only [h.kind, Sum.elim_inr, dn, Function.leftInverse_invFun h.en_inj _, Rec.past, Node.nat]; rfl
  Ω p c L e := by subst e; simp only [h.kind, Sum.elim_inr]
  eval hd c w ρ := by
    simp only [Sys.eval, h.kind, Sum.elim_inr, Function.leftInverse_invFun h.emb_inj _]; rfl
  EQ := h.rows
theorem unif_snd {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {μ : Law α} {c : α → β × γ} (u : Unif μ c) (p p' : γ) :
    μ.P (fun ρ => (c ρ).2 = p) = μ.P fun ρ => (c ρ).2 = p' := by
  rw [unif_pr u (·.2 = p), unif_pr u (·.2 = p'), ← ClaimLayer.Pr_equiv (Equiv.prodCongr (Equiv.refl β) (Equiv.swap p p'))]
  exact ClaimLayer.Pr_congr fun a => by simp [Equiv.swap_apply_eq_iff]

theorem LeafOK.ty {Z : Tip C F B} (h : R.LeafOK id Z) : R.TyOK id where
  last := by simp [h.kind]
  pos ρ := by
    simp only [h.kind, Sum.elim_inl]
    exact ⟨(card_pos.mp (h.t0.trans_eq (Z.draw _).1.2.symm)).image _, image_subset_iff.mpr fun _ _ => mem_range.mpr (h.ix.2 _),
      card_image_le.trans_eq (Z.draw _).1.2⟩
  loc r b f f' e p a := by
    subst e
    have := a.2
    refine ⟨a.1, ?_⟩
    simp only [rpos, Rec.pre, h.kind, Sum.elim_inl] at this p ⊢
    exact Z.acc_local p this
  small := Seven.small h.seven
  ε0 := h.sound.ε0
  ev := by simp only [h.kind, Sum.elim_inl, ClaimLayer.Delta]; omega
  leaf _ := ⟨by simpa only [h.kind, Sum.elim_inl] using h.wb, Seven.cov h.seven, Seven.hasL h.seven⟩
  node n := absurd (by simp [leaf, h.kind]) n
theorem NodeOK.ty {Y : Node C F B K' _ _} (h : R.NodeOK id Y) : R.TyOK id where
  last := by simp [h.kind]
  pos ρ := by
    simp only [h.kind, Sum.elim_inr]
    exact ⟨univ_nonempty.image _, image_subset_iff.mpr fun _ _ => mem_range.mpr (h.ix _), card_image_le⟩
  loc r b f f' e p a := by
    subst e
    have := a.2
    refine ⟨a.1, ?_⟩
    simp only [rpos, Rec.pre, h.kind, Sum.elim_inr] at this p ⊢
    exact fun c hc => Y.acc_local p (this c hc)
  small := Six.small h.six
  ε0 := h.ε0
  ev := by simp [h.kind]
  leaf l := absurd l (by simp [leaf, h.kind])
  node _ := by
    refine ⟨fun hd c p p' q => ?_, fun p c L e => ⟨0, by subst e; simp [h.kind]⟩, fun r b f c L e hc ad a nv nb => ?_⟩
    · by_cases e : default = q <;> simp only [h.kind, Sum.elim_inr, e, and_true, and_false]
      exact unif_snd h.coins.2.1 p p'
    · have := Six.hasN h.six h.node r b f c L e hc ad a nv nb
      subst e
      exact ⟨this.1, this.2.trans (by simp [Rec.pre, h.kind])⟩

variable (h : R.OK)
include h
/-- The built system meets all hypotheses of Sys.OK on the IOPs. -/
theorem OK.sys : R.sys.OK where
  leaf_inj := h.leaf_inj
  node_inj := h.node_inj
  two id := one_pos.trans (h.types id).last
  pos_ne id ρ := ((h.types id).pos ρ).1
  pos_sub id ρ := ((h.types id).pos ρ).2.1
  pos_card id ρ := ((h.types id).pos ρ).2.2
  V_local r b f f' := (h.types _).loc r b f f' rfl
  B_small p c L := (h.types _).small p c L rfl
  ε0 id := (h.types id).ε0
  ev id := (h.types id).ev
  L r b f c l _ := ((h.types _).leaf l).2.2 r b f c rfl
  cov id A l := ((h.types id).leaf l).2.1 A
  io id := (h.types id).last
  pt id hd c p p' q n := ((h.types id).node n).1 hd c p p' q
  side p c L n := ((h.types _).node n).2.1 p c L rfl
  shape p c L := congrArg _ (Function.leftInverse_invFun (h.emb_inj _) _)
  N r b f c L n := ((h.types _).node n).2.2 r b f c L rfl
  rp id hd c := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.rd id hd c
    obtain ⟨s1, s2, s3, s⟩ := h.sh id hd c
    refine ⟨⟨a1, a2, a3, a4, a5, a6, le_max_left _ _, le_max_left _ _, le_max_left _ _, Or.inr ⟨h.two, le_rfl⟩⟩, fun L ru => ?_⟩
    have p := (h.wt.α0 id hd c).2 L ru
    refine (add_le_add (add_le_add (nu_le _ _ (mul_pos s1 p)) (nu_le _ _ (mul_pos s2 p))) (nu_le _ _ (mul_pos s3 p))).trans ?_
    show _ ≤ R.α id hd c
    nlinarith
  wn1 id hd c := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (h.wt.α0 id hd c).1)
    (le_add_of_nonneg_right (h.wt.weights.Ψ0 id hd c))
  wb id hd c al := by
    by_cases l : R.leaf id
    · simpa only [Sys.wh, if_pos l] using ((h.types id).leaf l).1
    · simpa only [Sys.wh, Sys.w, if_neg l] using h.wt.wb id hd c l al
  W0 := h.W0
  W0' := h.W0'
theorem OK.weights : R.sys.Weights R.Ψ := h.wt.weights
end Kit
end LoggedLedger
