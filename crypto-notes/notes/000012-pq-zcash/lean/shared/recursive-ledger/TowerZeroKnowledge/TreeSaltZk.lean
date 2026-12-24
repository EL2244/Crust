import TowerZeroKnowledge.CosetLeafZk
import TowerZeroKnowledge.TreeSaltLevels
/-! Zero knowledge with tree salts, at the prover that the verifier accepts. -/
open Finset Classical HashProofs HashProofs.CompileCore
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT CosetLeafHiding
variable {F K Sd Q Msg Cell S : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype F] [CharP K 2] [Fintype Sd] [Fintype Q]
namespace SP
variable {P1 P2 P3 V X1 X2 X3 Ky K1 K2 K3 Z Z3 R1 R2 R3 : Type} [Fintype P1] [Fintype P2] [Fintype P3] [AddCommGroup V] [Fintype V]
  [AddCommGroup X1] [Fintype X1] [AddCommGroup X2] [Fintype X2] [Fintype X3] [Nonempty X3] [Fintype Ky] [AddGroup Ky] {Ξ : Type} [Fintype Ξ] [AddGroup Ξ] [Fintype K1] [Nonempty K1] [Fintype K2] [Nonempty K2] [Fintype K3] [Nonempty K3]
  [Fintype Z] [Fintype Z3] [Fintype R1] [Fintype R2] [Fintype R3]
/-- the public side of one attempt: statement, leaf hashes, node blocks, strategy (it reads key and tops) -/
structure Pub (P : SP F K Sd Q Msg Cell S) (P1 P2 P3 V Ky Z Z3 R1 R2 R3 : Type) where
  px : ℕ → K
  hs : Fin P.n → P.Col × V → Z
  b1 : (Fin P.t × P3) × P2 → Blk P1 Z Z R1
  b2 : Fin P.t × P3 → Blk P2 Z Z R2
  b3 : Fin P.t → Blk P3 Z Z3 R3
  St : Ky → (Fin P.t → Z3) → List (List K) → Cell
variable {P : SP F K Sd Q Msg Cell S} (N : NL F K Cell) (o : K) (J1 : Finset (ℕ × ℕ)) (J2 : Finset ℕ) (enc : List K → Msg) (dK : Msg → ℕ → K) (eG eF : List K → Msg) (eS : List K → S)
  (mk : ℕ → ℕ → Prop) (st : Fin P.n → Fin P.t) (e : ((Fin P.t × P3) × P2) × P1 ≃ Fin P.n) (T : Ky → V → P.Col) (B1 : K1 → X1 → P1 → V) (B2 : K2 → X2 → P2 → X1) (B3 : K3 → X3 → P3 → X2)
  (a : P.Pub P1 P2 P3 V Ky Z Z3 R1 R2 R3)
noncomputable def Pub.tree : Tree (Fin P.t) P1 P2 P3 P.Col V Ky Z Z3 R1 R2 R3 (List (List K)) :=
  ⟨fun x => a.hs (e x), a.b1, a.b2, a.b3, fun k d v j => (P.pos (P.Gd N o J1 J2 eG eF eS a.px) (a.St k d) v).map fun q => let x := e.symm (P.ps q j); (x.1.1.2, x.1.2, x.2, ())⟩
/-- the secret side: Hs = the keyed hash of the body; W, U, ok, off = table, U0, key and salts as the seeded prover would fill them -/
structure Sec (P : SP F K Sd Q Msg Cell S) (B V Ky Ξ : Type) where
  Hs : B → Ξ
  W : Ξ → ℕ → ℕ → F
  U : Ξ → ℕ → P.kk
  ok : Ξ → Ky
  off : Ξ → Fin P.n → V
noncomputable def Pub.real (s : P.Sec _ V Ky Ξ) := (a.tree N o J1 J2 eG eF eS e).HT T B1 B2 B3 s.Hs s.ok (fun u x => P.leaf N mk (s.W u.1) (s.U u.1) u.2 (e x)) (fun _ u x => s.off u.1 (e x))
  fun k d u => P.vwR N o J1 J2 eG eF eS mk a.px (s.W u.1) (s.U u.1) (a.St k d) u.2
noncomputable def Pub.ideal := (a.tree N o J1 J2 eG eF eS e).Id T (fun v x => P.ans v x.1.1.1) fun k d => P.vwS N o J1 J2 enc dK eG eF eS st a.px (a.St k d)
variable {N o J1 J2 enc dK eG eF eS mk st e T B1 B2 B3} [Fintype Cell] {ε : ℝ}
theorem tree_nl (hP : P.OK ε) (kd : N.kd = 16 * P.H) (z : N.HZ P.w P.t mk J1 J2) (h : N.OK ε) (ho : o ≠ 0 ∧ o ≠ 1) (hd : ∀ m, dK (enc m) = (m.getD · 0)) (ps : ∀ q j, st (P.ps q j) = j)
    (se : ∀ x, st (e x) = x.1.1.1) (t0 : 0 < P.t) (hT : DU T) (d1 : DU B1) (d2 : DU B2) (d3 : DU B3) (a : List (Rel (Fin P.t) V Ky Z3 R1 R2 R3 (List (List K))) → P.Pub P1 P2 P3 V Ky Z Z3 R1 R2 R3)
    (s : List _ → P.Sec _ V Ky Ξ) (R : ∀ l x (ω : P.Mk N), N.Rel (N.bits P.w (N.tab mk ((s l).W x) ω)) (a l).px) (m : ℕ) (φ) (a0 : ∀ l, 0 ≤ φ l) (a1 : ∀ l, φ l ≤ 1) :
    |seq (fun l => (a l).real N o J1 J2 eG eF eS mk e T B1 B2 B3 (s l)) m [] φ - seq (fun l => (a l).ideal N o J1 J2 enc dK eG eF eS st e T) m [] φ| ≤
      √(m * (Fintype.card (Fin P.t) * ((Fintype.card Z3 + Fintype.card (P3 × P2 × P1 × Unit) * Fintype.card (R3 × R2 × R1 × V)) / Fintype.card X3)) / 2) +
      (√(m * (Fintype.card (Fin P.t × P3) * ((Fintype.card Z + Fintype.card (P2 × P1 × Unit) * Fintype.card (R2 × R1 × V)) / Fintype.card X2)) / 2) +
      (√(m * (Fintype.card ((Fin P.t × P3) × P2) * ((Fintype.card Z + Fintype.card (P1 × Unit) * Fintype.card (R1 × V)) / Fintype.card X1)) / 2) +
      √(m * (Fintype.card (((Fin P.t × P3) × P2) × P1) * (Fintype.card Z / Fintype.card V)) / 2))) := by
  simp only [Pub.real, Tree.HT_eq]
  refine tree_many hT d1 d2 d3 (fun l => (a l).tree N o J1 J2 eG eF eS e) _ _ _ _ _ (fun l x => unif_mix fun y => leaf_unif hP kd z t0 ((s l).W y) ((s l).U y) (e x)) []
    (fun l k d v n => pr_mix fun y => ?_) (fun l k d ω x y => ?_) m φ a0 a1
  · dsimp only; exact law hP kd z h ho hd ps (a l).px ((s l).W y) ((s l).U y) (R l y) ((a l).St k d) v n
  obtain ⟨q, b, c⟩ := Option.map_eq_some_iff.mp y
  simp only [Prod.mk.injEq, and_true] at c
  have : e.symm (P.ps q x.1.1.1) = x := Prod.ext (Prod.ext (Prod.ext (by rw [← se, e.apply_symm_apply, ps]) c.1) c.2.1) c.2.2
  rw [← se]; exact ans_ok hP h.ni.2.1 _ _ _ _ ω.2 (e x) (decide_eq_true ⟨q, b, by rw [se, ← e.symm_apply_eq.mp this]⟩)
end SP
#print axioms SP.tree_nl
end TowerProofs
