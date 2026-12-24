import Join.SealHead
import Join.SealMet
/-! Typed kinds of item make a seal. -/
open Finset Module Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Real Frame NarrowNodeRig
section
variable {B K ι Ty : Type} [Field B] [Field K] [Algebra F2 K] [Algebra B K] [Fintype B] [Fintype K] [CharP K 2] [Fintype ι] [DecidableEq ι]
  {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} {k : Seal.Kp ι} {Z : Reads (F.heads is) P} (s n : Ty → ℕ)
/-- Groups of items by type, within the degree bound and 2^21 sites. -/
def Small {α : Type} (x : List (Ty × List α)) : Prop :=
  (∀ a ∈ x, Nat.clog 2 (n a.1) + Nat.clog 2 x.length + Nat.clog 2 a.2.length ≤ 32) ∧ (x.map fun a => a.2.length * s a.1).sum ≤ 2 ^ 21
theorem Types.fills (Θ : Types K B K ι (Fin 128) ℕ (List K) Z) (ex : Θ.Ex) {x : List (Θ.Ty × List (Shown S))}
    (sm : Small (Θ.pr · |>.s) (Θ.pr · |>.nr) x) (f : ∀ a ∈ x, ∀ y ∈ a.2, Θ.kind a.1 y ∧ ∃ v : Fin _ → _,
      (Θ.pr a.1).row (Θ.key y) (fun m => Seal.up K (Θ.p.io (v m))) = 0) : ∃ z, Θ.Met z ∧ ∀ a ∈ x, ∀ y ∈ a.2, ∃ i, Θ.At z y i := by
  let x' := x.map (Prod.map id (List.map Θ.key))
  have e : ∀ z ∈ x', ∃ a ∈ x, z = (a.1, a.2.map Θ.key) := fun z m => (List.mem_map.1 m).imp fun _ => .imp_right .symm
  refine ⟨(⟨x', fun a => ?_, ?_⟩, ex), fun a => ?_, fun a m y u => ?_⟩
  · obtain ⟨z, m, q⟩ := e _ (List.getElem_mem a.2)
    show Nat.clog 2 (Θ.pr x'[a.1].1).nr + _ + Nat.clog 2 x'[a.1].2.length ≤ _
    rw [q, List.length_map, List.length_map]; exact sm.1 z m
  · refine le_of_eq_of_le ((Fin.sum_univ_fun_getElem x' fun a => a.2.length * (Θ.pr a.1).s).trans ?_) sm.2
    simp [x', Function.comp_def]
  · refine (fun z m i l => ?_ : ∀ z ∈ x', ∀ i < z.2.length, ∃ v : Fin (Θ.pr z.1).C → _,
      (Θ.pr z.1).row (z.2.getD i default) (fun m => Seal.up K (Θ.p.io (v m))) = 0) _ (List.getElem_mem a.2)
    obtain ⟨z, o, rfl⟩ := e z m
    rw [List.getD_eq_getElem _ _ l, List.getElem_map]
    exact (f z o _ (List.getElem_mem _)).2
  · obtain ⟨i, l, rfl⟩ := List.getElem_of_mem m
    obtain ⟨j, l', rfl⟩ := List.getElem_of_mem u
    have l2 : i < x'.length := l.trans_eq (List.length_map _).symm
    refine ⟨(⟨i, l2⟩, j), ?_⟩
    show j < (x'[i]'l2).2.length ∧ Θ.kind (x'[i]'l2).1 _ ∧ (x'[i]'l2).2.getD j default = Θ.key _
    rw [List.getElem_map]
    exact ⟨l'.trans_eq (List.length_map _).symm, (f _ m _ u).1, by simp [l']⟩
/-- Typed kinds make a seal: eq is met, and lists of items in Fit close. -/
theorem typed_types {bat : Ty → Bool} {kind Fit : Ty → _} (h : ∀ τ, Typed K k Z (bat τ) (kind τ) (Fit τ) (s τ) (n τ)) (cB : Fintype.card B = 2 ^ 32)
    (cK : Fintype.card K = 2 ^ 128) (cι : Fintype.card ι = 320) : ∃ Θ : Types K B K ι (Fin 128) ℕ (List K) Z, Θ.Honest ∧ ∀ x, Small s n x →
    (∀ a ∈ x, ∀ y ∈ a.2, kind a.1 y ∧ Fit a.1 y) → ∃ z, Θ.Met z ∧ ∀ a ∈ x, ∀ y ∈ a.2, ∃ i, Θ.At z y i := by
  choose Y _ Sg κ b c using fun E : {E // E ∈ Seal.ents} => have h := Seal.ents_hold _ E.2
    built_shuts cB cK rfl h.last h.shape.2.2.1.2.2 _ h.shape.2.2.2 h.inner
  choose g dec _ gs gn h using h
  let β := finBasisOfFinrankEq F2 K (dim7 cK)
  refine ⟨{ Ty := Ty, It := List S.Rec, Ex := Unit, pr := g, ord := fun _ => default, p := k, ι := .refl _
            em := .of (emb (by simp [cι])) _ _ (fun _ => rfl) fun _ => rfl, sb := emb (by simp [cι]), jb := emb (by simp), e := β, es := β.traceDual
            dual := fun j j' => by rw [β.trace_traceDual_mul]; try simp [eq_comm]
            cards := ⟨cB, cK⟩, Y := Y, Sg := Sg, built := b, κ := κ, key := recs, kind := kind, dec := dec
            eq := fun τ y v a => (h τ y a).1 v }, fun E => c E 0, fun x sm f => Types.fills _ () ?_ fun a m y u =>
      ⟨(f a m y u).1, (h _ _ (f a m y u).1).2 (f a m y u).2⟩⟩
  rwa [← funext gs, ← funext gn] at sm
end
/-- Symbols whose bits are the coordinates in a basis have such a π, and 0 is written as zeros. -/
theorem low_exists {B K : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K] (β : Basis (Fin 16) F2 B) :
    ∃ (sy : Byte × Byte ≃ B) (π : B →ₗ[F2] K), Low sy π ∧ sy (0, 0) = 0 := by
  obtain ⟨e⟩ : Nonempty (Fin 128 × Byte ≃ (Fin 15 → F2)) := ⟨Fintype.equivOfCardEq (by simp)⟩
  replace e : {e : Fin 128 × Byte ≃ (Fin 15 → F2) // e 0 = 0} := ⟨e.trans (.subRight (e 0)), sub_self _⟩
  let f : Byte × Byte ≃ F2 × Fin 128 × Byte := ⟨fun x => ((⟨x.1 % 2, by omega⟩ : Fin 2), ⟨x.1 / 2, by omega⟩, x.2),
    fun x : Fin 2 × _ => (⟨2 * x.2.1 + x.1, by omega⟩, x.2.2), fun x => Prod.ext (Fin.ext (Nat.div_add_mod _ _)) rfl,
    fun x : Fin 2 × _ => Prod.ext (Fin.ext (by dsimp only; omega)) (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)⟩
  refine ⟨f.trans (((Equiv.refl _).prodCongr e.1).trans ((Fin.consEquiv fun _ => F2).trans β.equivFun.symm.toEquiv)),
    (IsScalarTower.toAlgHom F2 B K).toLinearMap ∘ₗ β.equivFun.symm.toLinearMap ∘ₗ (Fin.consLinearEquiv F2 fun _ => F2).toLinearMap ∘ₗ
      .inr F2 F2 _ ∘ₗ LinearMap.funLeft F2 F2 Fin.succ ∘ₗ β.equivFun.toLinearMap, fun x y => ?_, ?_⟩
  · refine (algebraMap B K).injective.eq_iff.trans (β.equivFun.symm.injective.eq_iff.trans ((Fin.consLinearEquiv F2 fun _ : Fin 16 => F2).injective.eq_iff.trans
      ((LinearMap.inr_injective (R := F2) (M := F2)).eq_iff.trans ?_)))
    simp only [LinearMap.comp_apply, Equiv.trans_apply, LinearEquiv.coe_toEquiv, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact e.1.injective.eq_iff.trans (Prod.ext_iff.trans (and_congr_left' Fin.ext_iff))
  · exact (congrArg β.equivFun.symm (funext (Fin.cases rfl (congrFun e.2)))).trans (map_zero _)
end LoggedLedger
