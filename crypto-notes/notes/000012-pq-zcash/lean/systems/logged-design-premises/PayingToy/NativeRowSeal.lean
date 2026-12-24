import PayingToy.CloserProgram
import PayingToy.GrindingLeafProver
import Join.SealKinds
/-! A seal with one native row an item (TOY), its reader, and finders that meet one value only. -/
open Finset Module Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger NarrowNodeRig
section
variable {B K ι : Type} [Field B] [Field K] [Algebra F2 K] [Algebra B K] [Fintype B] [Fintype K] [CharP K 2] [Fintype ι] [DecidableEq ι]
/-- No call; one row, a public word that is 0 iff g holds. -/
noncomputable def Prg.native {N It : Type} (g : It → Prop) : Prg K N It where
  bat := false; C := 0; s := 1; nr := 1; le := Nat.zero_le _
  Wi := Unit
  Cv := Empty
  row ρ _ _ := if g ρ then 0 else 1
  circ _ _ := ⟨0, 0, 0, 0, Empty.elim, Empty.elim, 0, fun _ _ h => absurd rfl h, nofun⟩
  cd := Empty.elim
  cd_eq _ _ := rfl
  top _ _ _ := Nat.zero_le _
  view := 0
  pub o ρ _ := o 0 * if g ρ then 0 else 1
  φ _ _ := LinearMap.proj ()
  weigh o ρ io x h := (h ()).trans (by simp [Seal.Circ.rhs])
variable {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (Z : Reads (F.heads is) P)
theorem native_types (k : Seal.Kp ι) (dc : Shown S → Data F) (d0 : Data F) (cB : Fintype.card B = 2 ^ 32) (cK : Fintype.card K = 2 ^ 128)
    (cι : Fintype.card ι = 320) : ∃ Θ : Types K B K ι (Fin 128) ℕ (List K) Z, (Θ.Honest' ∧ Nonempty Θ.Ex) ∧ (∀ τ, IsEmpty (Θ.pr τ).Cv) ∧
    (∀ τ y v, Θ.dec τ (Θ.key y) v = dc y) ∧ ∀ y : Shown S, Z.Passes (y.fill (dc y)) → ∃ x, Θ.Met x ∧ ∃ i, Θ.At x y i := by
  obtain ⟨Y, _, Sg, κ, b, c⟩ := back_exists cB cK
  let β := finBasisOfFinrankEq F2 K (dim7 cK)
  refine ⟨{ Ty := Unit, It := Option (Shown S), Ex := Unit, pr := fun _ => .native fun ρ => ∀ y ∈ ρ, Z.Passes (y.fill (dc y)), ord := fun _ => default
            p := k, ι := .refl _
            em := .of (emb (by simp [cι])) _ _ (fun _ => rfl) fun _ => rfl, sb := emb (by simp [cι]), jb := emb (by simp), e := β, es := β.traceDual
            dual := fun j j' => by rw [β.trace_traceDual_mul]; try simp [eq_comm]
            cards := ⟨cB, cK⟩, Y := Y, Sg := Sg, built := b, κ := κ, key := some, kind := fun _ _ => True, dec := fun _ ρ _ => ρ.elim d0 dc
            eq := fun τ y v _ e => by_contra fun n => one_ne_zero ((if_neg fun h => n (h y rfl)).symm.trans (congrFun e (0 : Fin 1))) },
    ⟨c, ⟨()⟩⟩, fun _ => (inferInstance : IsEmpty Empty), fun _ _ _ => rfl, fun y h => ?_⟩
  refine (Types.fills _ () (x := [((), [y])]) ⟨List.forall_mem_singleton.2 ?_, ?_⟩ (List.forall_mem_singleton.2 (List.forall_mem_singleton.2
    ⟨trivial, 0, funext fun _ => if_pos (by rintro _ ⟨⟩; exact h)⟩))).imp fun _ => .imp_right fun a => a _ (.head _) _ (.head _)
  · show Nat.clog 2 1 + Nat.clog 2 1 + Nat.clog 2 1 ≤ 32
    simp
  · show 1 * 1 + 0 ≤ _
    norm_num
variable {Z}
theorem Closer.read_eq {G : Spec S} (Θ : Closer B K K ι (Fin 128) Z G K) {dc : Shown S → Data F} (h : ∀ τ y v, Θ.dec τ (Θ.key y) v = dc y) {ts e}
    (v : Θ.seals.V9 ts e.bare) : Θ.seals.read ts e = e.bare.fill (dc e.bare) :=
  (dif_pos v).trans (congrArg _ ((dif_pos v.choose_spec.2.2).trans (h _ _ _)))
end
theorem clash_same {Str Hash : Type} (h : Str → Hash) (nd) (k a p) : ∀ ys, clashH h nd k a a p ys ys = (a, a)
  | [] => rfl
  | _ :: _ => if_pos rfl
theorem filt_one {Ω V : Type} {val : Ω → Option V} {u} (h : ∀ a, ∀ v ∈ val a, v = u) {A} : ∀ l, filt val 1 u ∅ l ≠ .fail A
  | [] => by simp [filt]
  | a :: l => by
    rw [filt, if_neg (by simp)]
    split_ifs with e
    · nofun
    · rw [show val a = none from Option.eq_none_iff_forall_ne_some.2 fun v x => e (h a v x ▸ x)]
      simpa using filt_one h l
namespace Flat
variable {S : CompiledLine.Sys} {B : Bind S} {M : Main S} (U : Flat B M) {id hd} {b : S.Sl → S.Body}
  (h : ∀ H π, U.Out H π → π.rc.id = id ∧ π.rc.hd = hd ∧ ∀ c ∈ U.gs id hd, π.bd c = b c)
theorem of_table {s u p π} : ∀ {l}, U.table s u p l = some π → ∃ H, U.Out H π
  | [], e => nomatch e
  | a :: l, e => by
    rw [table] at e
    split_ifs at e
    exacts [⟨a, (pick_mem e).2.1⟩, of_table e]
include h
theorem no_dev (H tp) : ¬ U.Dev H tp := by
  rintro ⟨s, π, V, a, f, -⟩
  refine filt_one (fun H' v m => ?_) _ f
  obtain ⟨π', a', rfl⟩ := of_val m
  obtain ⟨x, y, z⟩ := h _ _ a.2.1
  obtain ⟨x', y', z'⟩ := h _ _ a'.2.1
  exact (vl_eq (x'.trans x.symm) (y'.trans y.symm)).2 fun c g => by rw [x', y'] at g; rw [z c g, z' c g]
theorem same_bd {H H' π π' c} (o : U.Out H π) (o' : U.Out H' π') (g : c ∈ U.gs π.rc.id π.rc.hd) : π'.bd c = π.bd c := by
  obtain ⟨x, y, z⟩ := h _ _ o
  rw [x, y] at g
  rw [z c g, (h _ _ o').2.2 c g]
end Flat
theorem never {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] (P : Space X I) {A : X → (I → List X) → Prop} (h : ∀ H tp, ¬ A H tp) (x) :
    P.MeanU (fun H tp => ind (A H tp)) ≤ x :=
  le_trans (le_of_eq (Eq.trans (congrArg _ (funext fun H => funext fun tp => (if_neg (h H tp) : _ = (0 : ℝ)))) (by simp [Space.MeanU]))) zero_le
end LoggedLedger
