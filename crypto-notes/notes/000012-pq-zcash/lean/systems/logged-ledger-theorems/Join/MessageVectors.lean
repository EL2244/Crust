import Join.PressStatement
import Join.HonestMessages
import Join.JointObject
/-! Messages as finite vectors. Message 2 is a function of the first coin, R and the parts; message 3 of W. A type that
reads its messages through parsers. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open ClaimLayer
def pad {α : Type} [Zero α] {n : ℕ} (v : Fin n → α) (i : ℕ) : α := if h : i < n then v ⟨i, h⟩ else 0
section
variable {B : Type} [Field B]
/-- The coefficients on the basis N. -/
noncomputable def cf (n : ℕ) (p : B[X]) : Fin n → B := Classical.epsilon fun v => nv n (pad v) = p
theorem nv_pad (n : ℕ) (v : ℕ → B) : nv n (pad fun i : Fin n => v i) = nv n v :=
  sum_congr rfl fun i hi => by rw [pad, dite_eq_left (mem_range.1 hi)]
theorem nv_cf {d : ℕ} {p : B[X]} (h : p.natDegree ≤ d) : nv (d + 1) (pad (cf (d + 1) p)) = p :=
  Classical.epsilon_spec (p := fun v => nv (d + 1) (pad v) = p) ((nv_onto h).elim fun v e => ⟨_, (nv_pad _ v).trans e⟩)
end
abbrev M2 (B L H P S Hn : Type) (d : ℕ) := (Fin (d + 1) → H → B) × (P → L) × (S → L) × (S → L) × (Hn → L)
def toMsgs {B L H P S Hn : Type} [Zero B] [Zero L] {d n : ℕ} (a : M2 B L H P S Hn d) (b : Fin n → L) : Msgs B L H P S Hn :=
  ⟨pad a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2, pad b⟩
noncomputable def vec3 {B L U : Type} [Field B] [Field L] [Algebra B L] [Fintype U] (κ : Module.Basis U B L) (n : ℕ)
    (W : U → B[X]) (i : Fin n) : L := ∑ u, cf n (W u) i • κ u
namespace Lay
variable {B L H D U I S J Je G0 Gp Wk Sp Qc G Hn : Type} {m : ℕ} [Field B] [Field L] [Algebra B L] [Fintype B]
  [Fintype L] [Fintype H] [Fintype D] [Fintype U] [Fintype I] [Fintype S] [Fintype J] [Fintype Je] [Fintype G0] [Fintype Gp]
  [Fintype Wk] [Fintype Sp] [Fintype Qc] [Fintype G] [Fintype Hn] [Nonempty (G0 ⊕ Gp)]
  [CharP B 2] (Y : Lay B L D I S J Je G0 Gp (Wk ⊕ Sp) Qc m) (κ : Module.Basis U B L) (ν : Hn ↪ L) (ι : S ↪ Hn) (k d : ℕ)
  (kq : Cl Je J → G0 ⊕ Gp → B) (cq : Fin m → J → L) (g : G) (r : ∀ σ, Y.gates.Rs σ) (θ : Coin2 L S J Je)
noncomputable def vec2 (R : H → B[X]) (y : Cl Je J × S → L) : M2 B L H (Cl Je J × S) S Hn d :=
  (fun i e => cf (d + 1) (R e) i, y + Y.shift kq cq r, Y.gates.e r y, Y.gates.f r y,
    fun a => (Y.tail (ι.trans ν) r y).2.2.eval (ν a))
theorem carries_vec (hn : 2 * Fintype.card S - 2 < Fintype.card Hn) {R : H → B[X]} {W : U → B[X]} (hR : Low d R)
    (hW : Low (d + k) W) (y) : Y.Carries κ ν ι k d kq cq g r θ ⟨g, r, R, y, Y.dl θ, W⟩
      (toMsgs (Y.vec2 ν ι d kq cq r R y) (vec3 κ (d + k + 1) W)) := by
  refine ⟨?_, Prod.ext rfl (Prod.ext rfl (Lagrange.eq_interpolate ν.injective.injOn
    ((deg_lt_iff _ _).2 (.inr ((prod_deg _ _ _).trans_lt hn)))).symm), fun i h => dite_eq_right (by omega),
    fun i h => dite_eq_right (by omega)⟩
  simp only [parse, toMsgs, vec2, add_sub_cancel_right, Pre.mk.injEq, true_and]
  exact ⟨_root_.funext fun e => .trans (sum_congr rfl fun i hi => by simp only [pad, mem_range.1 hi, dite_true]) (nv_cf (hR e)),
    _root_.funext fun u => .trans (sum_congr rfl fun i hi => by
      simp only [pad, mem_range.1 hi, dite_true, vec3, κ.repr_sum_self]) (nv_cf (hW u))⟩
end Lay

namespace Plan
variable {E B L Gc Gs Cs Sp A : Type} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra (ZMod 2) L] [Algebra B L]
  [IsScalarTower (ZMod 2) B L] [Algebra E B] [Algebra E L] [CharP B 2] [Fintype E] [Fintype B] [Fintype L] [Fintype Gc]
  [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup A] [Fintype A] {r : Row} [NeZero r.S] [NeZero r.P]
  (p : Plan E B L Gc Gs Cs Sp A r) {m : ℕ} (a : ℕ) [NeZero a]
abbrev V2 (B L : Type) [Field B] [Algebra (ZMod 2) B] (r : Row) :=
  M2 B L (Fin r.η) (Cl (Fin 2) (Fr B) × Fin r.s) (Fin r.s) (Fin (2 * r.s - 1)) r.d
abbrev V3 := Fin (r.d + 2 ^ p.ka + 1) → L
abbrev Cm := Col B (Fin r.η) (Fin p.nr) (Fin 8)
/-- Coefficients, public constants, and how coins, columns and messages are read. -/
structure Reading (m : ℕ) (Hd Port Msg Sym Chal : Type) where
  Yf : Hd → Port → p.LayT m
  kq : Hd → Port → Cl (Fin 2) (Fr B) → (Gc ⊕ Gs) ⊕ Fin (8 * r.s) → B
  cq : Hd → Port → Fin m → Fr B → L
  c : Hd → Port → Fin m → L
  split : ∀ hd q, (p.lay Yf hd q).Split (kq hd q) (cq hd q) (c hd q)
  col : Sym → p.Cm
  w1 : Chal → p.Raw1
  w2 : Chal → Coin2 L (Fin r.s) (Fr B) (Fin 2)
  w3 : Chal → Raw3 r a
  rd2 : Msg → V2 B L r
  rd3 : Msg → p.V3
namespace Reading
variable {p a} {Hd Port Msg Sym Chal : Type} (Q : p.Reading a m Hd Port Msg Sym Chal)
noncomputable def rs (ρ : Chal) := adj p.tag p.cs p.sec p.hs p.ω p.hω (Q.w1 ρ).2
noncomputable def mR (b : Msg) (e : Fin r.η) : B[X] := nv (r.d + 1) (pad (Q.rd2 b).1 · e)
noncomputable def my (hd : Hd) (q : Port) (ρ : Chal) (b : Msg) := (Q.rd2 b).2.1 - (p.lay Q.Yf hd q).shift (Q.kq hd q) (Q.cq hd q) (Q.rs ρ)
noncomputable def mT (_ : Hd) (_ : Port) (_ : Chal) (b : Msg) : Tail L (Fin r.s) := Lay.ptail p.ν (toMsgs (Q.rd2 b) (0 : p.V3))
noncomputable def mW (_ : Hd) (_ : Port) (_ : Chal) (_ : Msg) (_ : Chal) (b : Msg) (u : Fin 8) : B[X] :=
  nv (r.d + 2 ^ p.ka + 1) fun i => p.κ.repr (pad (Q.rd3 b) i) u
/-- The type; Plan.sound, rows, coins, ap, apprOK apply to it. -/
noncomputable def three : Three Hd Port Msg Sym Chal B L := p.three a Q.Yf Q.col Q.w1 Q.w2 Q.w3 Q.mR Q.my Q.mT Q.mW
def Acc (hd : Hd) (q : Port) (ρ0 ρ1 ρ : Chal) (f : ℕ → Sym) (m1 m2 : Msg) : Prop := let T := Q.three
  AccT (T.n hd q) T.κ T.x T.M T.Γ T.d T.pt T.draw (T.ok hd q ρ0 ρ1 m1) (T.pre hd q ρ0 ρ1 m1 m2) (T.orc f) univ (T.c3 ρ)
/-- It accepts iff the parsed vectors pass the four tests. -/
theorem check (hd q ρ0 ρ1 ρ f m1 m2) :
    (p.lay Q.Yf hd q).Check p.κ p.ν (ι r) p.pt p.x (hankel (.refl _) p.ew) (2 ^ p.ka) r.d (Q.kq hd q) (Q.cq hd q) (Q.c hd q)
      (Q.w1 ρ0).1 (Q.rs ρ0) (Q.w2 ρ1) (toMsgs (Q.rd2 m1) (Q.rd3 m2)) (Q.three.orc f) (p.draw a (Q.w3 ρ)) ↔
    Q.Acc hd q ρ0 ρ1 ρ f m1 m2 :=
  p.wire_check a Q.Yf Q.col Q.w1 Q.w2 Q.w3 Q.split hd q ρ0 ρ1 ρ f (toMsgs (Q.rd2 m1) (0 : p.V3)) (toMsgs (Q.rd2 m1) (Q.rd3 m2))
/-- The accepted views at three challenges. -/
abbrev Vs (hd : Hd) (q : Port) (ρ0 ρ1 ρ2 : Chal) := Views (p.lay Q.Yf hd q).inner p.κ p.x (nov B (2 ^ p.ka)) (hankel (.refl (Fin r.η)) p.ew) r.d
  (Q.w1 ρ0).1 (Q.rs ρ0) ((p.lay Q.Yf hd q).dl (Q.w2 ρ1)) (opened p.pt (p.draw a (Q.w3 ρ2)))
noncomputable def v2 (hd : Hd) (q : Port) (ρ0 : Chal) (R : Fin r.η → B[X]) (y : Cl (Fin 2) (Fr B) × Fin r.s → L) : V2 B L r :=
  (p.lay Q.Yf hd q).vec2 p.ν (ι r) r.d (Q.kq hd q) (Q.cq hd q) (Q.rs ρ0) R y
theorem mem_pos {ρ i} (h : i ∈ Q.three.pos ρ) : p.om (i + p.off) ∈ opened p.pt (p.draw a (Q.w3 ρ)) := by
  obtain ⟨z, hz, rfl⟩ := mem_image.1 h
  exact mem_image.2 ⟨z, hz, (congrArg (fun j => p.om (j + p.off)) (p.ix_pt _)).symm⟩
/-- Every accepted view, honest or simulated, on any port, is accepted once written as vectors and columns. -/
theorem passes (hs : 0 < r.s) {hd q ρ0 ρ1 ρ2 u} (hu : u ∈ Q.Vs hd q ρ0 ρ1 ρ2) {f m1 m2} (e1 : Q.rd2 m1 = Q.v2 hd q ρ0 u.1.R u.1.y)
    (e2 : Q.rd3 m2 = vec3 p.κ _ u.1.W) (e : ∀ i (h : i ∈ Q.three.pos ρ2), Q.col (f i) = u.2 ⟨_, Q.mem_pos h⟩) :
    Q.Acc hd q ρ0 ρ1 ρ2 f m1 m2 := by
  have : Nonempty (Fin r.s) := ⟨⟨0, hs⟩⟩
  have k := Lay.body_passes p.κ p.ν (ι r) r.d _ _ (Q.w2 ρ1) p.can (by have := p.sz; omega) (.refl _) (by simp) (Q.split hd q) _
    p.pt _ hu (Q.three.orc f) fun b => by
      obtain ⟨z, hz, e'⟩ := mem_image.1 b.2
      refine (e (p.ix b) (mem_image.2 ⟨z, hz, congrArg p.ix e'⟩)).trans (congrArg u.2 (Subtype.ext ?_))
      show p.om (p.ix b + p.off) = b
      rw [← e', p.ix_pt]; rfl
  obtain ⟨⟨g, ρ, R, y, δ, W⟩, cs⟩ := u
  obtain ⟨rfl : g = _, rfl : ρ = _, rfl : δ = _, cl, -⟩ := hu
  have w := cl.2.2.1
  rw [Fintype.card_fin] at w
  rw [← check, e1, e2, v2, Lay.carries_unique _ _ _ _ _ _ _ _ _ _ _
    (Lay.carries_vec _ p.κ p.ν (ι r) _ _ _ _ _ _ (Q.w2 ρ1) (by simp; omega) cl.1 w y) k.1]
  exact k.2
end Reading
end Plan
end LoggedLedger.ApprovalProof
