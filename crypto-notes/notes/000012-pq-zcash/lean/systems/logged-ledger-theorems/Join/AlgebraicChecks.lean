import Join.ApprovalRow
import Join.ClosedForms
/-! The algebraic tests joined to knowledge, and a type whose messages are the specified vectors (the field V of Three.Leaf). -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof.Lay
open ClaimLayer
variable {B L H D U I S J Je G0 Gp Wc Qc G St Pt Ω Hn : Type} {m : ℕ} [Field B] [Field L] [Algebra B L] [Fintype B]
  [Fintype L] [Fintype H] [Fintype D] [Fintype U] [Fintype I] [Fintype S] [Fintype J] [Fintype Je] [Fintype G0]
  [Fintype Gp] [Fintype Wc] [Fintype Qc] [Fintype G] [Fintype St] [Fintype Pt] [Fintype Ω] [Fintype Hn] [Nonempty (G0 ⊕ Gp)]
  [CharP B 2] (Y : Lay B L D I S J Je G0 Gp Wc Qc m) (κ : Module.Basis U B L) (ν : Hn ↪ L) (ι : S ↪ Hn) (pt : St × Pt ↪ B)
/-- The algebraic part of Check. -/
def Check {l : ℕ} (x : I → B) (Γ : G → (Rw D U → B) →ₗ[B] (H → B)) (k d : ℕ) (kq : Cl Je J → G0 ⊕ Gp → B)
    (cq : Fin m → J → L) (c : Fin m → L) (g : G) (r : ∀ σ, Y.gates.Rs σ) (θ : Coin2 L S J Je)
    (b : Msgs B L H (Cl Je J × S) S Hn) (O : B → Col B H D U) (z : Coin7 St Pt l) : Prop :=
  Y.T1 ι c r θ b ∧ T2 ν ι θ b ∧ Y.T3 k kq cq r θ b ∧ Opens pt z fun a => a ∈ univ ∧ Y.T4 κ x Γ k d g r θ b a (O a)
variable {om : ℕ → B} {n ka : ℕ} (ho : Cantor om n) (hk : 2 ^ ka ≤ n) (e : I ≃ Fin (2 ^ ka))
  (hn : Fintype.card Hn ≤ 2 * Fintype.card S - 1)
include ho hk hn
/-- Message 2 gives R, parts and tail, message 3 gives V: the type accepts iff Check holds. -/
theorem three_check {Hd Port Sym Chal : Type} {w : ℕ} (Yf : Hd → Port → Lay B L D I S J Je G0 Gp Wc Qc m) (r : Row)
    (eh : H ≃ Fin r.η) (ew : Rw D U ≃ Fin w) (draw : Ω → Coin7 St Pt r.l) (ix) (col : Sym → Col B H D U)
    (c1 : Chal → (Fin (r.η + w - 1) → B) × ∀ σ, Y.Rs σ) (c2 : Chal → Coin2 L S J Je) (c3 : Chal → Ω)
    {kq : Hd → Port → Cl Je J → G0 ⊕ Gp → B} {cq : Hd → Port → Fin m → J → L} {c : Hd → Port → Fin m → L}
    (sp : ∀ hd q, (Y.at Yf hd q).Split (kq hd q) (cq hd q) (c hd q)) (hd q ρ0 ρ1 ρ f) (m1 m2 : Msgs B L H (Cl Je J × S) S Hn) :
    let T := Y.three Yf r κ (fun ω => om (e ω)) (nov B (2 ^ ka)) (ι.trans ν) eh ew pt draw ix col c1 c2 c3
      (fun b e => nv (r.d + 1) (b.R · e)) (fun hd q ρ b => b.y - (Y.at Yf hd q).shift (kq hd q) (cq hd q) (c1 ρ).2)
      (fun _ _ _ b => ptail ν b) fun _ _ _ _ _ b u => nv (r.d + 2 ^ ka + 1) fun i => κ.repr (b.V i) u
    (Y.at Yf hd q).Check κ ν ι pt (fun ω => om (e ω)) (hankel eh ew) (2 ^ ka) r.d (kq hd q) (cq hd q) (c hd q) (c1 ρ0).1
      (c1 ρ0).2 (c2 ρ1) { m1 with V := m2.V } (T.orc f) (draw (c3 ρ)) ↔
    AccT (T.n hd q) T.κ T.x T.M T.Γ T.d T.pt T.draw (T.ok hd q ρ0 ρ1 m1) (T.pre hd q ρ0 ρ1 m1 m2) (T.orc f) univ (T.c3 ρ) :=
  check_iff κ _ r.d ν ι _ _ _ { m1 with V := m2.V } (sp hd q) ho hk e hn pt draw _ univ _
end Lay
end LoggedLedger.ApprovalProof
