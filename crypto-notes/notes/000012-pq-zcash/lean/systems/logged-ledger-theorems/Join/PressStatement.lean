import Join.AlgebraicChecks
import Join.UniformTape
import Join.WitnessFreeSimulator
/-! One statement for a press: raw tape symbols, the wire vectors, Check. The vectors are a function of the view; they
pass Check for all coins and have the simulator's law. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open ClaimLayer
theorem nv_inj {B : Type} [Field B] {n : ℕ} {v w : ℕ → B} (hv : ∀ i, n ≤ i → v i = 0) (hw : ∀ i, n ≤ i → w i = 0)
    (e : nv n v = nv n w) : v = w := _root_.funext fun i => by
  rcases le_or_gt n i with h | h
  · rw [hv i h, hw i h]
  refine sub_eq_zero.1 (congrFun (top_zero 0 n (fun j => v j - w j) ?_) ⟨i, h⟩)
  simpa only [nv, sum_range, zero_add, C_sub, sub_mul, sum_sub_distrib] using sub_eq_zero.2 e
namespace Lay
variable {B L H D U I S J Je G0 Gp Wk Sp Qc G St Pt Ω Hn : Type} {m l : ℕ} [Field B] [Field L] [Algebra B L] [Fintype B]
  [Fintype L] [Fintype H] [Fintype D] [Fintype U] [Fintype I] [Fintype S] [Fintype J] [Fintype Je] [Fintype G0] [Fintype Gp]
  [Fintype Wk] [Fintype Sp] [Fintype Qc] [Fintype G] [Fintype St] [Fintype Pt] [Fintype Ω] [Fintype Hn] [Nonempty (G0 ⊕ Gp)]
  [CharP B 2] (Y : Lay B L D I S J Je G0 Gp (Wk ⊕ Sp) Qc m) (κ : Module.Basis U B L) (ν : Hn ↪ L) (ι : S ↪ Hn) (k d : ℕ)
  (kq : Cl Je J → G0 ⊕ Gp → B) (cq : Fin m → J → L) (g : G) (r : ∀ σ, Y.gates.Rs σ) (θ : Coin2 L S J Je)
/-- b carries the prefix c with the honest tail, and nothing above the degrees. -/
def Carries (c : Pre B L H U (Cl Je J × S) (∀ σ, Y.gates.Rs σ) G) (b : Msgs B L H (Cl Je J × S) S Hn) : Prop :=
  Y.parse κ k d kq cq g r θ b = c ∧ ptail ν b = Y.tail (ι.trans ν) r c.y ∧ (∀ i, d + 1 ≤ i → b.R i = 0) ∧
    ∀ i, d + k + 1 ≤ i → b.V i = 0
theorem carries_unique {c} {b b' : Msgs B L H (Cl Je J × S) S Hn} (h : Y.Carries κ ν ι k d kq cq g r θ c b)
    (h' : Y.Carries κ ν ι k d kq cq g r θ c b') : b = b' := by
  obtain ⟨-, -, e1, e2, -, e3⟩ := Pre.mk.inj (h.1.trans h'.1.symm)
  obtain ⟨t1, t2⟩ := Prod.mk.inj (h.2.1.trans h'.2.1.symm)
  obtain ⟨t2, t3⟩ := Prod.mk.inj t2
  have a1 : b.R = b'.R := _root_.funext fun i => _root_.funext fun e => congrFun (nv_inj (fun i hi => congrFun (h.2.2.1 i hi) e)
    (fun i hi => congrFun (h'.2.2.1 i hi) e) (congrFun e1 e)) i
  have a2 : b.V = b'.V := _root_.funext fun i => κ.ext_elem fun u => congrFun (nv_inj (fun i hi => by simp [h.2.2.2 i hi])
    (fun i hi => by simp [h'.2.2.2 i hi]) (congrFun e3 u)) i
  have a3 : b.h = b'.h := _root_.funext fun a => by
    simpa only [Lagrange.eval_interpolate_at_node _ ν.injective.injOn (mem_univ a)] using congrArg (eval (ν a)) t3
  cases b; cases b'
  simp only [Msgs.mk.injEq]
  exact ⟨a1, sub_left_injective e2, t1, t2, a3, a2⟩
theorem carries_exists (hn : 2 * Fintype.card S - 2 < Fintype.card Hn) {R : H → B[X]} {W : U → B[X]} (hR : Low d R)
    (hW : Low (d + k) W) (y) : ∃ b, Y.Carries κ ν ι k d kq cq g r θ ⟨g, r, R, y, Y.dl θ, W⟩ b := by
  obtain ⟨b, e1, e2⟩ := parse_onto (kq := kq) (cq := cq) κ k d ν g r θ hn hR hW y (tl := Y.tail (ι.trans ν) r y) (prod_deg _ _ _)
  refine ⟨{ b with R := fun i => if i < d + 1 then b.R i else 0, V := fun i => if i < d + k + 1 then b.V i else 0 },
    .trans ?_ e1, e2, fun i hi => ite_eq_right (by omega), fun i hi => ite_eq_right (by omega)⟩
  simp only [parse, Pre.mk.injEq, true_and]
  exact ⟨_root_.funext fun _ => sum_congr rfl fun i hi => by simp only [mem_range.1 hi, ite_true],
    _root_.funext fun _ => sum_congr rfl fun i hi => by simp only [mem_range.1 hi, ite_true]⟩
instance : Nonempty (Msgs B L H (Cl Je J × S) S Hn) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
noncomputable def body (c : Pre B L H U (Cl Je J × S) (∀ σ, Y.gates.Rs σ) G) : Msgs B L H (Cl Je J × S) S Hn :=
  Classical.epsilon (Y.Carries κ ν ι k d kq cq g r θ c)

variable {Y kq cq} {om : ℕ → B} {n ka : ℕ} (ho : Cantor om n) (hk : 2 ^ ka ≤ n) (e : I ≃ Fin (2 ^ ka)) [Nonempty S]
  (hn : Fintype.card Hn = 2 * Fintype.card S - 1) {c : Fin m → L} (sp : Y.Split kq cq c)
  (Γ : G → (Rw D U → B) →ₗ[B] (H → B)) (pt : St × Pt ↪ B) (z : Coin7 St Pt l)
include ho hk hn sp
/-- Every accepted view, honest or simulated, on a true or a false port, is carried by vectors that pass Check. -/
theorem body_passes {v} (hv : v ∈ Views Y.inner κ (fun ω => om (e ω)) (nov B (2 ^ ka)) Γ d g r (Y.dl θ) (opened pt z))
    (O : B → Col B H D U) (hO : ∀ a : opened pt z, O a = v.2 a) :
    Y.Carries κ ν ι (2 ^ ka) d kq cq g r θ v.1 (Y.body κ ν ι (2 ^ ka) d kq cq g r θ v.1) ∧
    Y.Check κ ν ι pt (fun ω => om (e ω)) Γ (2 ^ ka) d kq cq c g r θ (Y.body κ ν ι (2 ^ ka) d kq cq g r θ v.1) O z := by
  have := Fintype.card_pos (α := S)
  have : Nonempty I := ⟨e.symm ⟨0, by positivity⟩⟩
  have a := sim_passes (ι.trans ν) (draw := fun _ : Unit => z) (ω := ()) hv O hO
  obtain ⟨⟨g', r', R, y, δ, W⟩, cs⟩ := v
  obtain ⟨rfl : g' = g, rfl : r' = r, rfl : δ = _, cl, -⟩ := hv
  have w := cl.2.2.1
  rw [Fintype.card_congr e, Fintype.card_fin] at w
  have s := Classical.epsilon_spec (Y.carries_exists κ ν ι (2 ^ ka) d kq cq g' r' θ (by omega) cl.1 w y)
  refine ⟨s, (check_iff κ Γ d ν ι _ _ θ _ sp ho hk e hn.le pt (fun _ : Unit => z) O univ ()).2 ?_⟩
  have y' := congrArg (·.y) s.1
  dsimp only [parse] at y'
  rw [body, y', s.2.1, s.1]
  exact a
end Lay
end LoggedLedger.ApprovalProof
