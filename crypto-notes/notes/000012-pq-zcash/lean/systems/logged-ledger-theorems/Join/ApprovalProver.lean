import Join.PlainLeafSimulation
import Join.MessageVectors
/-! The approval device as a Prover: raw tape symbols, the wire vectors, the simulator, zero knowledge. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open TapeTheorems TapeTheorems.CompiledLine
theorem E_of_P {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {μ : Law α} {ν : Law β} {φ : α → γ} {ψ : β → γ}
    (h : ∀ c, μ.P (φ · = c) = ν.P (ψ · = c)) (G : γ → ℝ) : μ.E (fun a => G (φ a)) = ν.E fun b => G (ψ b) := by
  rw [← μ.E_map φ G, ← ν.E_map ψ G]
  exact sum_congr rfl fun c _ => congrArg (· * G c) (by simpa only [Law.map, Law.P, Law.E, ind, mul_ite, mul_one, mul_zero] using h c)
theorem P_set {α : Type} (s : Set α) [Fintype s] [Nonempty s] (E : α → Prop) :
    (Law.uniform s).P (fun a => E a) = {v ∈ s | E v}.ncard / s.ncard :=
  (uniform_P _).trans (Pr_fibres (f := Subtype.val) (j := fun _ => ()) ⟨fun a _ => ⟨a.2, trivial⟩,
    fun _ _ _ _ e => Subtype.ext (Prod.mk.inj e).1, fun z hz => ⟨⟨z.1, hz.1⟩, trivial, rfl⟩⟩ E)

namespace Plan
variable {E B L Gc Gs Cs Sp A : Type} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra (ZMod 2) L] [Algebra B L]
  [IsScalarTower (ZMod 2) B L] [Algebra E B] [Algebra E L] [CharP B 2] [Fintype E] [Fintype B] [Fintype L] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {r : Row} [NeZero r.S] [NeZero r.P]
  {p : Plan E B L Gc Gs Cs Sp A r} {m a : ℕ} [NeZero a] {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash]
/-- A plain type of S that opens the columns of Q, finitely many requests, and writers that Q's parsers undo. -/
structure Device (Q : p.Reading a m S.Hd S.Port S.Msg S.Sym S.Chal) where
  id : S.Ty
  leaf : S.leaf id
  plain : ∀ i, S.b id i = 0
  last : S.last id = 2
  pos : S.pos id = Q.three.pos
  (Req Key : Type)
  [finQ : Fintype Req] [finK : Fintype Key]
  sl : Law S.Salt
  kl : Law Key
  col : S.Salt → S.Sym → S.Str
  root : Req → Key → (Fin (S.ℓ id) → S.Hash) → S.Root
  cl : S.T → S.Cl
  (x : Req → S.Hd) (y : Req → S.Port)
  wr2 : Req → V2 B L r → S.Msg
  wr3 : Req → p.V3 → S.Msg
  cw : p.Cm → S.Sym
  rd2 : ∀ e v, Q.rd2 (wr2 e v) = v
  rd3 : ∀ e v, Q.rd3 (wr3 e v) = v
  rdc : ∀ c, Q.col (cw c) = c
attribute [instance] Device.finQ Device.finK
namespace Device
variable {Q : p.Reading a m S.Hd S.Port S.Msg S.Sym S.Chal} (D : Device Q)
abbrev Sy (p : Plan E B L Gc Gs Cs Sp A r) := Lay.Raw B (Fin r.η) (Fin p.nr) (Fin 8) (Fin (2 ^ p.ka)) r.l
/-- A press: request, wire bytes, tape symbols. -/
abbrev Rc := D.Req × (Cs × Bool → E) × Sy p
abbrev Sc := D.Req × V2 B L r × p.V3 × (Fin (S.ℓ D.id) → Option p.Cm)
noncomputable abbrev Y (e : D.Req) := p.lay Q.Yf (D.x e) (D.y e)
/-- Pads, masks and rows after the overwrites; the last cell of M0 closes its sum. -/
noncomputable def rows (z : D.Rc) := (D.Y z.1).make p.x ⟨2 ^ p.ka - 1, Nat.sub_lt (by positivity) one_pos⟩
  (fun i => p.pack z.2.1 0 (.inl i)) z.2.2
noncomputable def parts (z : D.Rc) (ρ : S.Chal) :=
  (D.Y z.1).tru (Q.rs ρ) ((D.Y z.1).put (p.pack z.2.1 ((D.Y z.1).spare z.2.2)) (D.rows z).1)
noncomputable def m2 (z : D.Rc) (ρ0 : S.Chal) : V2 B L r :=
  Q.v2 (D.x z.1) (D.y z.1) ρ0 (honR (hankel (.refl _) p.ew) (Q.w1 ρ0).1 (D.rows z).2.1 (D.rows z).2.2) (D.parts z ρ0)
noncomputable def m3 (z : D.Rc) (ρ0 ρ1 : S.Chal) : p.V3 := vec3 p.κ _
  (honW (D.Y z.1).inner p.κ p.x (nov B (2 ^ p.ka)) (Q.rs ρ0) (D.parts z ρ0) ((D.Y z.1).dl (Q.w2 ρ1)) (D.rows z).2.2)
/-- Vectors and opened columns of a view. -/
noncomputable def enc (e : D.Req) (ρ0 ρ2 : S.Chal) (u : Pre B L (Fin r.η) (Fin 8) (Cl (Fin 2) (Fr B) × Fin r.s)
    (∀ σ, (D.Y e).gates.Rs σ) (Fin (r.η + p.w - 1) → B) × (opened p.pt (p.draw a (Q.w3 ρ2)) → p.Cm)) : D.Sc :=
  (e, Q.v2 (D.x e) (D.y e) ρ0 u.1.R u.1.y, vec3 p.κ _ u.1.W,
    fun i => if h : i.1 ∈ Q.three.pos ρ2 then some (u.2 ⟨_, Q.mem_pos h⟩) else none)
noncomputable instance (hd q ρ0 ρ1 ρ2) : Fintype (Q.Vs hd q ρ0 ρ1 ρ2) := (views_finite _ _ _ _ _ _ _ _ _).fintype
instance (hd q ρ0 ρ1 ρ2) : Nonempty (Q.Vs hd q ρ0 ρ1 ρ2) := (Lay.views_ne _ _ _ _ _ p.x.injective _ _ _ _).to_subtype
noncomputable def prover : Prover S where
  id := D.id
  leaf := D.leaf
  plain := D.plain
  Req := D.Req
  Rc := D.Rc
  Sc := D.Sc
  Key := D.Key
  sl := D.sl
  kl := D.kl
  col := D.col
  root := D.root
  cl := D.cl
  x := D.x
  y := D.y
  f z i := D.cw (fun h => ((D.rows z).2.1 h).eval (p.om (i + p.off)), fun j => ((D.rows z).2.2 j).eval (p.om (i + p.off)))
  msg z
    | ρ1 :: ρ0 :: _ => D.wr3 z.1 (D.m3 z ρ0 ρ1)
    | c => D.wr2 z.1 (D.m2 z (c.headD default))
  sc e l := (Law.uniform (Q.Vs (D.x e) (D.y e) (l.getD 0 default) (l.getD 1 default) (l.getD 2 default))).map
    fun u => D.enc e (l.getD 0 default) (l.getD 2 default) u
  sv z := (fun i => if i ≤ 1 then D.wr2 z.1 z.2.1 else D.wr3 z.1 z.2.2.1, fun i => (z.2.2.2 i).map D.cw)
/-- Uniform tape symbols, on the wire bytes v of each request. -/
noncomputable def coins (v : D.Req → Cs × Bool → E) (e : D.Req) : Law D.Rc := (Law.uniform (Sy p)).map fun ρ => (e, v e, ρ)
variable {Z : S.Hd → S.Port → Circ E L (Cs × Bool) Gc m} (hY : p.Lays Q.Yf Z) (h0 : 0 < r.l)
/-- The view on the rows of a press. -/
noncomputable def seen {z : D.Rc} (hv : (Z (D.x z.1) (D.y z.1)).Holds z.2.1) (ρ0 ρ1 ρ2 : S.Chal) :=
  view (D.Y z.1).inner p.κ p.x (nov B (2 ^ p.ka)) (hankel (.refl (Fin r.η)) p.ew) (Lay.fill (p.ok _ _ _)
    (p.laid hY hv ((D.Y z.1).spare z.2.2))) (Q.w1 ρ0).1 (Q.rs ρ0) ((D.Y z.1).dl (Q.w2 ρ1)) (opened p.pt (p.draw a (Q.w3 ρ2))) (D.rows z)
theorem view_eq {z : D.Rc} (hv) (ρ0 ρ1 ρ2) :
    D.prover.view z [ρ0, ρ1, ρ2] = D.prover.sv (D.enc z.1 ρ0 ρ2 (D.seen hY hv ρ0 ρ1 ρ2)) := by
  refine Prod.ext (_root_.funext fun i => ?_) (_root_.funext fun i => ?_)
  · show D.prover.msg z ([ρ0, ρ1, ρ2].take (max 1 (min i (S.last D.id)))).reverse = if i ≤ 1 then _ else _
    rw [D.last]
    split_ifs with h
    · rw [show max 1 (min i 2) = 1 by omega]; rfl
    · rw [show max 1 (min i 2) = 2 by omega]; rfl
  · show (if i.1 ∈ S.pos D.id ρ2 then _ else _) = Option.map D.cw (if h : i.1 ∈ Q.three.pos ρ2 then _ else _)
    rw [D.pos]
    split_ifs <;> rfl
include hY h0
theorem law (e) {v} (hv : (Z (D.x e) (D.y e)).Holds v) (ρ0 ρ1 ρ2) (Ev : _ → Prop) :
    ClaimLayer.Pr (fun ρ : Sy p => Ev (D.seen hY (z := (e, v, ρ)) hv ρ0 ρ1 ρ2)) =
      {u ∈ Q.Vs (D.x e) (D.y e) ρ0 ρ1 ρ2 | Ev u}.ncard / (Q.Vs (D.x e) (D.y e) ρ0 ρ1 ρ2).ncard := by
  have := Lay.tape_view (w := fun i => p.pack v 0 (.inl i)) ⟨2 ^ p.ka - 1, Nat.sub_lt (by positivity) one_pos⟩ (p.ok Q.Yf (D.x e) (D.y e))
    (p.laid hY hv) (x := p.x) (p.can.cells (by have := p.sz; omega) (.refl _)) (p.deg_eq h0) p.κ (hankel (.refl (Fin r.η)) p.ew)
    (Q.w1 ρ0).1 (Q.rs ρ0) ((D.Y e).dl (Q.w2 ρ1)) _ (fun ω => opened_off p.pt (p.draw a (Q.w3 ρ2)) (p.off_cells ω)) (opened_card _ _) Ev
  rw [Fintype.card_fin] at this
  exact (Pr_inst _ _ _).trans this
/-- Zero knowledge, for any wire bytes that meet the circuits. -/
theorem z1 {v : D.Req → Cs × Bool → E} (hv : ∀ e, (Z (D.x e) (D.y e)).Holds (v e)) : D.prover.Z1 (D.coins v) := by
  intro e l g n
  obtain ⟨ρ0, ρ1, ρ2, rfl⟩ := List.length_eq_three.1 (n.trans (congrArg (· + 1) D.last))
  refine (Law.E_map _ _ _).trans (.trans ?_ (Law.E_map _ _ _).symm)
  refine (E_of_P (ψ := fun ρ : Sy p => D.enc e ρ0 ρ2 (D.seen hY (z := (e, v e, ρ)) (hv e) ρ0 ρ1 ρ2)) (fun c => ?_)
    fun s => g (D.prover.sv s)).trans (Law.E_congr _ fun ρ => congrArg g (D.view_eq hY (z := (e, v e, ρ)) (hv e) ρ0 ρ1 ρ2).symm)
  exact (@P_set _ (Q.Vs (D.x e) (D.y e) ρ0 ρ1 ρ2) (_) (_) fun u => D.enc e ρ0 ρ2 u = c).trans ((uniform_P _).trans (D.law hY h0 e (hv e) ρ0 ρ1 ρ2 fun u => D.enc e ρ0 ρ2 u = c)).symm
/-- The honest device is accepted at all coins. -/
theorem complete (hs : 0 < r.s) {z : D.Rc} (hv : (Z (D.x z.1) (D.y z.1)).Holds z.2.1) (ρ0 ρ1 ρ2) :
    Q.Acc (D.x z.1) (D.y z.1) ρ0 ρ1 ρ2 (D.prover.f z) (D.prover.msg z [ρ0]) (D.prover.msg z [ρ1, ρ0]) := by
  have t := ((Lay.tape_bij (H := Fin r.η) (U := Fin 8) (w := fun i => p.pack z.2.1 0 (.inl i)) ⟨2 ^ p.ka - 1, Nat.sub_lt (by positivity) one_pos⟩
    (p.ok Q.Yf _ _) (p.laid hY hv) (x := p.x) (p.can.cells (by have := p.sz; omega) (.refl _)) (p.deg_eq h0)).mapsTo
    (Set.mem_univ z.2.2)).1
  rw [Fintype.card_fin] at t
  exact Q.passes hs (u := D.seen hY hv ρ0 ρ1 ρ2) (ApprovalProof.complete _ p.κ _ _ _ _ _ _ p.x.injective p.M_deg.le t) (D.rd2 _ _) (D.rd3 _ _)
    fun _ _ => D.rdc _
end Device
end Plan
end LoggedLedger.ApprovalProof
