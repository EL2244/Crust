import MainLines.Tools
import Extraction.Merkle
/-! Types, compiled proofs, objects, hypotheses, main line, needed items.
Rounds and positions count from 0; last = r - 1. All types share carrier types. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace TapeTheorems.CompiledLine

/-- τ_1 = (y, rt) and τ_i = (τ_(i-1), m_i). -/
inductive Tau (Port Hash Msg : Type) where
  | first (y : Port) (rt : Hash)
  | next (τ : Tau Port Hash Msg) (m : Msg)
def Tau.port {Port Hash Msg : Type} : Tau Port Hash Msg → Port
  | .first y _ => y
  | .next τ _ => τ.port

/-- Carrier types. -/
structure Car where
  (Ty Hd Sl Port Msg Cl Sym Salt Chal NV Wit Str Hash Root Dig Link K Word : Type)
  [finSl : Fintype Sl] [finChal : Fintype Chal] [finLink : Fintype Link] [neLink : Nonempty Link]
  [inhSym : Inhabited Sym] [inhChal : Inhabited Chal] [field : Field K] [finK : Fintype K]
  [finWord : Fintype Word] [inhWord : Inhabited Word] [inhPort : Inhabited Port]
attribute [instance] Car.finSl Car.finChal Car.finLink Car.neLink Car.inhSym Car.inhChal Car.field Car.finK
  Car.finWord Car.inhWord Car.inhPort

namespace Car
variable (C : Car)
abbrev T := Tau C.Port C.Root C.Msg
/-- One round: digest, clear part, and the answer of G. -/
structure Step where
  d : C.Dig
  cl : C.Cl
  lk : C.Link
  ρ : C.Chal
/-- A record (with all its links). -/
structure Rec where
  id : C.Ty
  hd : C.Hd
  st : ℕ → C.Step
  nv : C.Sl → C.NV
structure Body where
  y : C.Port
  rt : C.Root
  m : ℕ → C.Msg
  col : ℕ → C.Sym
  salt : ℕ → C.Salt
  path : ℕ → List C.Hash
inductive Qry where
  | step (id : C.Ty) (i : ℕ) (prev : C.Hd ⊕ C.Link) (d : C.Dig) (cl : C.Cl)
  | name (l : List (C.Link × (C.Sl → C.NV)))
/-- A query is sampled (none) or programmed with a challenge. -/
abbrev Ask := C.Qry × Option C.Chal
abbrev Ans := C.Link × C.Chal
/-- A prefix, without slot and content. past lists the earlier rounds, newest first. -/
structure Pre where
  id : C.Ty
  hd : C.Hd
  τ : C.T
  f : ℕ → C.Sym
  past : List C.Step
  cl : C.Cl
/-- An occurrence, with the record that V rebuilds. cnt c is the number of children of a live slot. -/
inductive Occ where
  | mk (rc : C.Rec) (cnt : C.Sl → Option ℕ) (kid : (c : C.Sl) → Fin ((cnt c).getD 0) → Occ)
variable {C}
def Body.τ (b : C.Body) : ℕ → C.T
  | 0 => .first b.y b.rt
  | i+1 => .next (b.τ i) (b.m (i+1))
def Rec.q (r : C.Rec) : ℕ → C.Qry
  | 0 => .step r.id 0 (.inl r.hd) (r.st 0).d (r.st 0).cl
  | i+1 => .step r.id (i+1) (.inr (r.st i).lk) (r.st (i+1)).d (r.st (i+1)).cl
def Rec.past (r : C.Rec) : ℕ → List C.Step
  | 0 => []
  | i+1 => r.st i :: r.past i
def Rec.pre (r : C.Rec) (τ : C.T) (f : ℕ → C.Sym) (i : ℕ) : C.Pre := ⟨r.id, r.hd, τ, f, r.past i, (r.st i).cl⟩
def Qry.round : C.Qry → ℕ
  | .step _ i _ _ _ => i
  | .name _ => 0
def Occ.rc : C.Occ → C.Rec
  | .mk rc _ _ => rc
/-- The content of a live slot. -/
def Occ.content : C.Occ → C.Sl → Option (List C.Rec)
  | .mk _ cnt kid, c => (cnt c).map fun _ => List.ofFn fun j => (kid c j).rc
/-- Where an occurrence stands: a top with its body, or child j at slot c of another occurrence. -/
inductive Placed (tops : List (C.Occ × C.Body)) : C.Occ → C.Body ⊕ (C.Occ × C.Sl × ℕ) → Prop
  | top {o b} : (o, b) ∈ tops → Placed tops o (.inl b)
  | kid {rc cnt kid p} (c j) : Placed tops (.mk rc cnt kid) p → Placed tops (kid c j) (.inr (.mk rc cnt kid, c, j))
end Car

section
variable {Str Hash : Type} (h : Str → Hash) (node : ℕ → Hash × Hash → Str)
/-- climb and clash of the Merkle tree model, for calls that name their height k. -/
def climbH : ℕ → Hash → ℕ → List Hash → Hash
  | _, x, _, [] => x
  | k, x, p, y :: ys => climbH (k + 1) (h (node k (kids p x y))) (p / 2) ys
noncomputable def clashH : ℕ → Str → Str → ℕ → List Hash → List Hash → Str × Str
  | k, a, a', p, y :: ys, y' :: ys' =>
      if h a = h a' then (a, a') else clashH (k + 1) (node k (kids p (h a) y)) (node k (kids p (h a') y')) (p / 2) ys ys'
  | _, a, a', _, _, _ => (a, a')
theorem clashH_coll (hn : ∀ k, Function.Injective (node k)) (ys : List Hash) : ∀ (ys' : List Hash) (k) (a a' : Str) (p : ℕ),
    a ≠ a' → ys.length = ys'.length → climbH h node k (h a) p ys = climbH h node k (h a') p ys' →
    Coll h (clashH h node k a a' p ys ys') := by
  induction ys with
  | nil => intro ys' k a a' p hne hl e; cases ys' with
    | nil => exact ⟨hne, e⟩
    | cons _ _ => simp at hl
  | cons y ys ih => intro ys' k a a' p hne hl e; cases ys' with
    | nil => simp at hl
    | cons y' ys' =>
      simp only [clashH]; split_ifs with hh
      · exact ⟨hne, hh⟩
      · exact ih ys' _ _ _ _ (fun e' => hh (kids_inj (hn _ e'))) (by simpa using hl) e
end

/-- The system of types and the constants. -/
structure Sys extends Car where
  leaf : Ty → Prop
  (last ℓ t io v e depth : Ty → ℕ)
  slots : Ty → Finset Sl
  /-- the slots of a leaf type are its groups; a leaf record names one -/
  pick : Ty → (Sl → NV) → Sl
  /-- the list of types in the header -/
  types : Ty → Hd → Sl → List Ty
  /-- native rules: on a header, and on a live slot -/
  allowed : Ty → Hd → Prop
  rule : Ty → Hd → Sl → List toCar.Rec → Prop
  nm : Hd → Sl → Link
  b : Ty → ℕ → ℕ
  law : Ty → ℕ → Law Chal
  pos : Ty → Chal → Finset ℕ
  V : toCar.Pre → (Sl → NV) → Chal → Prop
  Nat : Ty → Hd → Sl → List toCar.Rec → List toCar.Step → NV
  h : Str → Hash
  /-- columns and tree calls may name the type, tree calls the height too -/
  encLeaf : Ty → Salt × Sym → Str
  encNode : Ty → ℕ → Hash × Hash → Str
  /-- the entry of rt (a root or an upper layer) above a position -/
  cap : Ty → Root → ℕ → Hash
  /-- the digest maps; their collisions solve C' -/
  D : Ty → ℕ → toCar.T → Dig
  ε : Ty → ℕ → ℝ
  B : toCar.Pre → Sl → List toCar.Rec → Chal → Prop
  Rel : Ty → Hd → Port → Wit → Prop
  Dec : Ty → Hd → toCar.T → List toCar.Step → Cl → List (ℕ × Sym) → Wit
  /-- shape of the word and parameters of Read; the point in a challenge; a word as a matrix and back -/
  rp : Ty → Hd → Sl → RP K
  pt : ∀ id hd c, Chal → (rp id hd c).par.Cn
  /-- the part of the challenge that Read keeps fixed, and what other blocks add to the evaluation -/
  rest : Ty → Hd → Sl → Chal → Chal
  side : toCar.Pre → Sl → List toCar.Rec → Chal → K
  mat : ∀ id hd c, Word → (rp id hd c).par.Mat
  emb : ∀ id hd c, (rp id hd c).par.Mat → Word
  ev : Cl → Sl → K
  Ω : toCar.Pre → Sl → List toCar.Rec → Word
  slice : Ty → Hd → Sl → List toCar.Rec → ℕ → Word → toCar.Body
  φ : Ty → Hd → Sl → List toCar.Rec → Port → Word → Prop
  /- α_c, and the weight w_c of a node slot -/
  (α wn : Ty → Hd → Sl → ℝ)
  (wb W W' : ℝ)

namespace Sys
open Car
variable (S : Sys)
noncomputable def oracle : Oracle S.Ask S.Ans where
  γ a := match a with
    | (.step id i _ _ _, none) => (1 / 2) ^ S.b id i
    | _ => 1
  γ0 a := by split <;> positivity
  γ1 a := by split; exacts [pow_le_one₀ (by norm_num) (by norm_num), le_rfl]
  law a := (Law.uniform S.Link).prod <| match a with
    | (.step id i _ _ _, none) => S.law id i
    | (_, m) => Law.dirac (m.getD default)
def rpos (r : S.Rec) : Finset ℕ := S.pos r.id (r.st (S.last r.id)).ρ
def key (r : S.Rec) : S.Link × (S.Sl → S.NV) := ((r.st (S.last r.id)).lk, r.nv)
/-- The fields of a query that are parsed as links or names. -/
def Field (k : S.Link) : S.Qry → Prop
  | .step id _ (.inl hd) _ _ => ¬ S.leaf id ∧ ∃ c ∈ S.slots id, S.nm hd c = k
  | .step _ _ (.inr lk) _ _ => lk = k
  | .name l => k ∈ l.map (·.1)
def Accepts (r : S.Rec) (b : S.Body) (f : ℕ → S.Sym) : Prop :=
  S.V (r.pre (b.τ (S.last r.id)) f (S.last r.id)) r.nv (r.st (S.last r.id)).ρ
def Check (r : S.Rec) (b : S.Body) : Prop :=
  (∀ i ≤ S.last r.id, (r.st i).d = S.D r.id i (b.τ i)) ∧
  (∀ p ∈ S.rpos r, (b.path p).length = S.depth r.id ∧
    climbH S.h (S.encNode r.id) 0 (S.h (S.encLeaf r.id (b.salt p, b.col p))) p (b.path p) = S.cap r.id b.rt p) ∧
  S.Accepts r b b.col
def Valid (id : S.Ty) (hd : S.Hd) (c : S.Sl) (R : List S.Rec) (y : S.Port) (Ω : S.Word) : Prop :=
  (∀ j r, R[j]? = some r → S.Check r (S.slice id hd c R j Ω)) ∧ S.φ id hd c R y Ω
def NoBad (r : S.Rec) (b : S.Body) (f : ℕ → S.Sym) (c : S.Sl) (R : List S.Rec) (n : ℕ) : Prop :=
  ∀ i < n, ¬ S.B (r.pre (b.τ i) f i) c R (r.st i).ρ
/-- a^T Ω a' for the point (a, a') in ρ -/
def eval (id : S.Ty) (hd : S.Hd) (c : S.Sl) (Ω : S.Word) (ρ : S.Chal) : S.K :=
  FiniteLaws.Par.bil (S.mat id hd c Ω) (S.pt id hd c ρ)
def Clean (p : S.Pre) (x : ℕ × S.Sym) : Prop := x.2 = p.f x.1 ∧ ∃ nv ρ, S.V p nv ρ ∧ x.1 ∈ S.pos p.id ρ
noncomputable def w (id : S.Ty) (hd : S.Hd) (c : S.Sl) : ℝ :=
  if S.leaf id then 1 else S.wn id hd c
noncomputable def wh (id : S.Ty) (hd : S.Hd) (c : S.Sl) : ℝ :=
  if S.leaf id then 1 + S.v id / (S.e id + 1) else S.w id hd c
/-- The slots that a record can show live, and their number. -/
noncomputable def live (r : S.Rec) : Finset S.Sl := if S.leaf r.id then {S.pick r.id r.nv} else S.slots r.id
noncomputable def cnt (i : S.Ty) : ℝ := if S.leaf i then 1 else #(S.slots i)
theorem live_card (r : S.Rec) : (#(S.live r) : ℝ) = S.cnt r.id := by unfold live cnt; split_ifs <;> simp
theorem live_w (r : S.Rec) : ∑ c ∈ S.live r, (S.w r.id r.hd c - 1) = ∑ c ∈ S.slots r.id, (S.w r.id r.hd c - 1) := by
  unfold live w; split_ifs <;> simp
/-- F_c, v_c and Ξ_c. -/
noncomputable def F (id : S.Ty) (hd : S.Hd) (c : S.Sl) : ℝ := ((S.types id hd c).map S.cnt).sum
noncomputable def vs (id : S.Ty) (hd : S.Hd) (c : S.Sl) : ℝ := ((S.types id hd c).map fun i => ind (S.leaf i) * S.v i).sum
noncomputable def Ξ (id : S.Ty) (hd : S.Hd) (c : S.Sl) : ℝ := ((S.types id hd c).map fun i => (S.last i + 2) / S.W' +
  (S.t i + 2) * (if S.leaf i then 1 + (S.v i : ℝ) / (S.e i + 1) else 1) / S.W).foldr max 0

/-- Shapes, the leaf and node conditions, and the constants of the extractor. -/
structure OK : Prop where
  leaf_inj : ∀ id, Function.Injective (S.encLeaf id)
  node_inj : ∀ id k, Function.Injective (S.encNode id k)
  two : ∀ id, 0 < S.last id
  pos_ne : ∀ id ρ, (S.pos id ρ).Nonempty
  pos_sub : ∀ id ρ, S.pos id ρ ⊆ range (S.ℓ id)
  pos_card : ∀ id ρ, #(S.pos id ρ) ≤ S.t id
  V_local : ∀ r b f f', (∀ p ∈ S.rpos r, f p = f' p) → S.Accepts r b f → S.Accepts r b f'
  B_small : ∀ (p : S.Pre) c R, (S.law p.id p.past.length).P (S.B p c R) ≤ S.ε p.id p.past.length
  ε0 : ∀ id i, 0 ≤ S.ε id i
  ev : ∀ id, S.e id < S.v id
  L : ∀ r b f c, S.leaf r.id → c ∈ S.slots r.id → S.NoBad r b f c [] (S.last r.id) → S.ε r.id (S.last r.id) <
    (S.law r.id (S.last r.id)).P (fun ρ => ∃ nv, S.V (r.pre (b.τ (S.last r.id)) f (S.last r.id)) nv ρ) →
    ∀ ps : List (ℕ × S.Sym),
    (ps.map (·.1)).Nodup → ps.length = S.v r.id →
    ps.countP (fun x => ¬ S.Clean (r.pre (b.τ (S.last r.id)) f (S.last r.id)) x) ≤ S.e r.id →
    S.Rel r.id r.hd b.y (S.Dec r.id r.hd (b.τ (S.last r.id)) (r.past (S.last r.id)) (r.st (S.last r.id)).cl ps)
  cov : ∀ id A, S.leaf id → #A < S.v id → (S.law id (S.last id)).P (fun ρ => S.pos id ρ ⊆ A) ≤ S.ε id (S.last id)
  io : ∀ id, S.io id < S.last id
  pt : ∀ id hd c p p' q, ¬ S.leaf id → (S.law id (S.io id)).P (fun ρ => S.pt id hd c ρ = p ∧ S.rest id hd c ρ = q) =
    (S.law id (S.io id)).P fun ρ => S.pt id hd c ρ = p' ∧ S.rest id hd c ρ = q
  side : ∀ (p : S.Pre) c R, ¬ S.leaf p.id → ∃ u : S.Chal → _ → S.K, ∀ ρ,
    S.side p c R ρ = ∑ i, (S.pt p.id p.hd c ρ).1 i * u (S.rest p.id p.hd c ρ) i
  shape : ∀ (p : S.Pre) c R, S.emb p.id p.hd c (S.mat p.id p.hd c (S.Ω p c R)) = S.Ω p c R
  N : ∀ r b f c R, ¬ S.leaf r.id → c ∈ S.slots r.id → R.map (·.id) = S.types r.id r.hd c → S.Accepts r b f →
    r.nv c = S.Nat r.id r.hd c R (r.past (S.last r.id + 1)) → S.NoBad r b f c R (S.last r.id + 1) →
    let Ω := S.Ω (r.pre (b.τ (S.io r.id)) f (S.io r.id)) c R
    S.Valid r.id r.hd c R b.y Ω ∧ S.ev (r.st (S.io r.id + 1)).cl c = S.eval r.id r.hd c Ω (r.st (S.io r.id)).ρ +
      S.side (r.pre (b.τ (S.io r.id)) f (S.io r.id)) c R (r.st (S.io r.id)).ρ
  /-- Read: distinct points, l_j ≥ k_j, ν_j ≥ 6, characteristic 2, and α large enough at slots that can be live -/
  rp : ∀ id hd c, (S.rp id hd c).par.OK ∧ ∀ R, S.rule id hd c R → (S.rp id hd c).α ≤ S.α id hd c
  wn1 : ∀ id hd c, 1 ≤ S.wn id hd c
  wb : ∀ id hd c, S.allowed id hd → S.wh id hd c ≤ S.wb
  W0 : 0 < S.W
  W0' : 0 < S.W'
/-- Weights: w_c = (1 + α_c)(1 + Ψ_c), and the native rules imply the weight condition. -/
structure Weights (Ψ : S.Ty → S.Hd → S.Sl → ℝ) : Prop where
  Ψ0 : ∀ id hd c, 0 ≤ Ψ id hd c
  w_eq : ∀ id hd c, S.wn id hd c = (1 + S.α id hd c) * (1 + Ψ id hd c)
  W : ∀ id hd c R, S.rule id hd c R → (R.map fun r => ∑ c' ∈ S.slots r.id, (S.w r.id r.hd c' - 1)).sum ≤ Ψ id hd c

/-- The queries of r were answered with g = 0 (rounds beyond the last repeat round 0, a normal form). -/
def Chain (L : List (S.Ask × S.Ans)) (r : S.Rec) : Prop :=
  (∀ i, S.last r.id < i → r.st i = r.st 0) ∧ ∀ i ≤ S.last r.id, ∃ m, ((r.q i, m), (r.st i).lk, (r.st i).ρ) ∈ L
/-- What V tests at one occurrence. -/
def Local (L : List (S.Ask × S.Ans)) (o : S.Occ) : Prop :=
  S.Chain L o.rc ∧ S.allowed o.rc.id o.rc.hd ∧ (S.leaf o.rc.id → o.content (S.pick o.rc.id o.rc.nv) = some [] ∧
    ∀ c R, o.content c = some R → c = S.pick o.rc.id o.rc.nv ∧ R = []) ∧
  ∀ c R, o.content c = some R → c ∈ S.slots o.rc.id ∧ (¬ S.leaf o.rc.id → R.map (·.id) = S.types o.rc.id o.rc.hd c ∧
    (∃ m ρ, ((.name (R.map S.key), m), S.nm o.rc.hd c, ρ) ∈ L) ∧
    o.rc.nv c = S.Nat o.rc.id o.rc.hd c R (o.rc.past (S.last o.rc.id + 1)) ∧ S.rule o.rc.id o.rc.hd c R)
def Fresh (L : List (S.Ask × S.Ans)) (r : S.Rec) : Prop := ∃ a, ((r.q 0, none), a) ∈ L
/-- An item with the occurrence that gives rec(u), and that occurrence's place. -/
structure Item where
  o : S.Occ
  c : S.Sl
  par : S.Body ⊕ (S.Occ × S.Sl × ℕ)
variable {S}
abbrev Item.rc (a : S.Item) : S.Rec := a.o.rc
def Item.R (a : S.Item) : List S.Rec := (a.o.content a.c).getD []
noncomputable abbrev Item.w (a : S.Item) : ℝ := S.w a.rc.id a.rc.hd a.c
noncomputable abbrev Item.wh (a : S.Item) : ℝ := S.wh a.rc.id a.rc.hd a.c
end Sys

/-- A new link or name equals an earlier one or a field seen so far. -/
def Clash {S : Sys} (t : Tree S.Ask S.Ans) (flds : t.Fork → Finset S.Link) (H : t.Run) : Prop :=
  ∃ e ∈ t.log H, e.2.1 ∈ flds e.1 ∨ ∃ e' ∈ t.past e.1, e'.2.1 = e.2.1

open Car in
/-- The main line and the needed items. The log holds the sampled and the programmed answers with g = 0. -/
structure Main (S : Sys) where
  t : Tree S.Ask S.Ans
  fresh : ∀ H, ((t.qlog H).map (·.1.1)).Nodup
  /-- only leaf queries are programmed, and q_i only if lk_(i-1) was -/
  prog : ∀ H q ρ a, ((q, some ρ), a) ∈ t.qlog H → ∃ id i prev d cl, q = .step id i prev d cl ∧ S.leaf id ∧
    ∀ lk, prev = .inr lk → ∃ q' ρ' ρ'', ((q', some ρ'), lk, ρ'') ∈ t.qlog H
  /-- the fields in this and earlier queries, to G or G' -/
  flds : t.Fork → Finset S.Link
  flds_own : ∀ s k, S.Field k (t.qry s).1 → k ∈ flds s
  flds_mono : ∀ s, ∀ e ∈ t.past s, flds e.1 ⊆ flds s
  tops : t.Run → List (S.Occ × S.Body)
  sims : t.Run → List (S.Rec × S.Body)
  /-- the bodies of all tops pass their tests -/
  Read : t.Run → Prop
  accepted : ∀ H o p, Placed (tops H) o p → S.Local (t.qlog H) o
  top_ok : ∀ H, Read H → ∀ z ∈ tops H, S.Check z.1.rc z.2
  sim_ok : ∀ H, ∀ z ∈ sims H, S.Check z.1 z.2
  /-- one occurrence for each needed item, by any rule -/
  Need : t.Run → Finset S.Item
  need_ok : ∀ H, ∀ a ∈ Need H, (¬ Clash t flds H ∧ Read H) ∧ Placed (tops H) a.o a.par ∧ S.Fresh (t.qlog H) a.rc ∧
    a.o.content a.c ≠ none
  need_one : ∀ H, ∀ a ∈ Need H, ∀ a' ∈ Need H, a.rc.q 0 = a'.rc.q 0 → a.c = a'.c → a = a'
  need_all : ∀ H, ¬ Clash t flds H → Read H → ∀ o p c, Placed (tops H) o p → S.Fresh (t.qlog H) o.rc →
    o.content c ≠ none → ∃ a ∈ Need H, a.rc.q 0 = o.rc.q 0 ∧ a.c = c
end TapeTheorems.CompiledLine
