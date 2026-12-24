import Extraction.RealGame
import Extraction.Stops
import Extraction.Example
/-! Toy 5: the real authority game on the ledger of toy 3. The prover opens a witness for the port. The adversary
asks for key 1 and goes on if it matches its digest. It reuses the column of an honest approval under key 0 in an
approval of another input. -/
open Finset BigOperators Classical
namespace TapeTheorems.Toy
open Ledger Approver

noncomputable def A5 : Approver S3 L where
  enc := .inl
  inj := Sum.inl_injective
  h_eq _ := rfl
  id := ()
  Gb := Unit
  Rc := Bool
  Zc := Unit
  gl _ := Law.uniform _
  fl q := (Law.uniform _).prod (S3.oracle.law q)
  split q g := by
    rw [half, Law.E_prod, Law.E_prod]
    simp [Law.E, Law.uniform, Fintype.sum_option]; ring
  nl _ _ := Law.uniform Unit
  sl := Law.uniform Unit
  cap := 1
  root _ := false
  stmt := id
  port := id
  wit := id
  lab := rfl
  rel _ _ h := h
  y o := o.y
  port_y _ := rfl
  coins _ _ o := (Law.uniform Unit).map fun _ => o.y
  f r _ := ((r, false), false)
  msg _ _ _ := ()
  no _ _ := False
  answers _ := by rw [Law.P_not, Law.P_false]; norm_num
  zl _ _ := Law.uniform _
  zv X _ _ := (fun _ => (), fun _ => some ((X.2, false), false))
def claim5 (ok : Prop) (ak ρ : Bool) (w : L.Key × Bool) : Claim S3 L 2 :=
  ⟨[txKeyed], ok, 0, o3 ak, prf1 (txKeyed, 0) ak w none ρ⟩
noncomputable def F5 (ak : Fin 2 → Bool) : A5.Foe 2 :=
  .reveal 1 fun sk => .approve 0 (txKeyed, 1) (o3 (ak 0)) fun r => match r.bind fun z => z.2.2 ⟨0, Nat.one_pos⟩ with
    | none => .done (claim5 False false false default)
    | some w => .query ((π3 false false).q 0) fun a => .done (claim5 (L.h (.c1 sk) = ak 1) (ak 0) a.2.2 w.1)
theorem cst {α : Type} [Fintype α] (μ : Law α) {f : α → ℝ} {c : ℝ} (h : ∀ a, f a = c) : μ.E f = c :=
  (μ.E_congr h).trans (μ.E_const c)
theorem z1 : ∀ e ρ g, A5.z (A5.prover.x e, A5.prover.y e) ρ g = (A5.prover.coins e).E fun r => g (A5.prover.view r ρ) := by
  intro e ρ g
  refine (cst (Law.uniform Unit) fun _ => ?_).trans
    ((Law.E_map (Law.uniform Unit) (fun _ => e.1.2.2.y) _).trans (cst _ fun _ => rfl)).symm
  refine congrArg g (Prod.ext rfl (funext fun p => (if_pos ?_).symm))
  exact mem_singleton.mpr (Nat.lt_one_iff.mp p.2)
theorem grind5 (q) (f : A5.prover.Full → ℝ) (c : ℝ) (h : ∀ a, f (none, a) = c) (h' : ∀ g a, f (some g, a) = 0) :
    (A5.prover.full q).E f = c / 2 := by
  refine (A5.split q f).trans ?_
  simp only [h, h', half, Law.E_const]; ring
/-- (Z1) holds, and the adversary steals, with a body that passes Check, with probability 1/4. -/
theorem toy_real : (∀ e ρ g, A5.z (A5.prover.x e, A5.prover.y e) ρ g =
      (A5.prover.coins e).E fun r => g (A5.prover.view r ρ)) ∧
    A5.prover.Within (A5.whole A5.Read F5) 1 1 ∧ A5.real A5.Read F5 = 1 / 4 := by
  refine ⟨z1, fun i => (congrArg (A5.prover.Within · 1 1) (dif_pos rfl)).mpr ⟨le_rfl, fun r => ?_⟩,
    cst (Law.uniform _) (f := fun i => A5.prover.val 1 (A5.prover.real none)
      (A5.play A5.Read (keyAt (S := S3) (L := L) (U := 2) i) (F5 (aks (S := S3) (L := L) (keyAt (S := S3) (L := L) (U := 2) i))) [] []) fun _ => none) fun i => ?_⟩
  · dsimp only; split
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  refine (congrArg (A5.prover.val 1 (A5.prover.real none) · fun _ => none) (dif_pos rfl)).trans ?_
  unfold Prover.val Prover.real
  refine (Law.E_map _ _ _).trans ?_
  refine cst _ fun _ => ?_
  refine cst _ fun s => ?_
  refine cst (Law.uniform Unit) fun ν => ?_
  refine (if_neg fun h => h.1 rfl).trans ?_
  refine Eq.trans (grind5 _ _ (1 / 2) (fun a => ?_) fun g a => ?_) (by norm_num)
  · have ne : (π3 false false).q 0 ≠ ⟨(), 0, (txKeyed, 1), [()], none⟩ := fun e => by cases e
    have c : ∀ r ρ, A5.prover.cols r ρ ⟨0, Nat.one_pos⟩ = some ((r, false), false) := fun _ _ => if_pos (mem_singleton_self _)
    dsimp only
    rw [ite_self]
    refine (if_pos ⟨rfl, id⟩).trans ((dif_neg (Nat.lt_irrefl 0)).trans ?_)
    simp only [Option.map_some, Option.bind_some, c, play, Prover.val]
    refine (congrArg (Option.elim · _ _) (Function.update_of_ne ne _ _)).trans ?_
    refine grind5 _ _ 1 (fun b => (one_mul _).trans (ind_pos ?_)) fun g b => (one_mul _).trans (ind_neg fun h => ?_)
    · refine ⟨⟨rfl, fun e he => ?_⟩, ⟨List.mem_cons_self, rfl, rfl, show (0 : Fin 2) ∉ [1] by decide, fun h => ?_⟩, check1 (Or.inr rfl), rfl⟩
      · rw [List.mem_singleton.mp he]; exact Function.update_self _ _ _
      · cases List.mem_singleton.mp h
    · cases (Function.update_self _ _ _).symm.trans (h.1.2 _ List.mem_cons_self)
  · dsimp only
    rw [ite_self]
    refine (if_neg fun h => Option.some_ne_none g h.1).trans ((one_mul _).trans (ind_neg ?_))
    exact fun h => h.1.1
end TapeTheorems.Toy
