import Vrf.Symmetric.Statement.AsconIdeal
import Vrf.Symmetric.Ideal.Witness.Sums
/-! # The budgets admit a quantum player -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Witness
open Common hiding right
open Classical Vrf.Core Qrom Function
open Vrf.Math (F2)
section
variable {Z G K : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K) (φ : M.X → F2)
/-- One query on both directions of P at 0, and one on the hashes of the seed and of an input. -/
def onBoth : M.keyed.tested.Player Prop := fun _ => sums (fun i => .inl (.inr (i = 0, 0))) fun _ => φ
def onHashes (x : M.In) : M.keyed.tested.Player Prop := fun pk =>
  sums (fun i => .inl (.inl (.inl (if i = 0 then M.seedAt pk.1 else M.inputAt pk x)))) fun _ r => φ (M.block _ r)
end
/-- Each of the two players meets the budget of a mode at one query, and does not meet it at one classical call with no layer. -/
def ModeQuantum : Prop := ∀ (Z G K : Type) (V : Z → Type) (RG : G → Type) [∀ g, Nonempty (RG g)] (M : Mode V RG K) ν φ x, M.Ok ν →
  Surjective φ → (Mode.Budget (onBoth M φ) 1 1 0 1 1 0 0 ∧ Mode.Budget (onHashes M φ x) 1 1 0 1 1 0 0) ∧
    ∀ q d h q' n, ¬ Mode.Budget (onBoth M φ) q' 0 1 q d h n ∧ ¬ Mode.Budget (onHashes M φ x) q d h q' 0 1 n
theorem modeQuantum : ModeQuantum := fun Z G K V RG _ M ν φ x ok hφ => by
  have ne : ∀ c, Nonempty (Two M.Ans M.keyed.tested.Reply c) := fun
    | .inl (.inl (.inl z)) => let ⟨r, _⟩ := (ν z).support_nonempty; ⟨r⟩
    | .inl (.inl (.inr g)) => inferInstanceAs (Nonempty (RG g)) | .inl (.inr _) => ⟨(0 : M.X)⟩
    | .inr (.output _) | .inr (.peek _) => ⟨none⟩ | .inr (.act a) => a.elim
  have onto {z} (h : (ν z).map (M.block z) = unif M.X) : Surjective fun r => φ (M.block z r) := hφ.comp fun y => by
    obtain ⟨r, -, e⟩ := (PMF.mem_support_map_iff ..).1 (h ▸ PMF.mem_support_uniformOfFintype y : y ∈ ((ν z).map (M.block z)).support)
    exact ⟨r, e⟩
  have pk : M.S × M.R := Classical.arbitrary _
  refine ⟨⟨⟨fun _ => (sums_holds ..).1 fun _ => rfl, fun _ => (sums_holds ..).1 fun _ => rfl, fun _ => calls_sums fun _ => rfl⟩,
    ⟨fun _ => (sums_holds ..).1 fun _ => rfl, fun _ => (sums_holds ..).1 fun _ => rfl, fun _ => calls_sums fun _ => rfl⟩⟩,
    fun q d h q' n => ⟨fun b => (sums_holds ..).2 ne (by simp) (fun _ => ⟨rfl, hφ⟩) _ _ _ (.inr rfl) (b.perm pk),
      fun b => (sums_holds ..).2 ne ?_ (Fin.forall_fin_two.2 ⟨⟨(ok.seeds _).1, onto (ok.seeds _).2⟩, (ok.hashes ..).1, onto (ok.hashes ..).2⟩)
        _ _ _ (.inr rfl) (b.hash pk)⟩⟩
  simpa using ((ok.inputs pk).2 x).symm
end Vrf.Symmetric.Ideal.Witness

namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Core Qrom Function _root_.Vrf.Symmetric.Ideal.Witness
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (In : Type) (e : (z : Z') → Prog Z V (V' z))
/-- The first bit of a block. -/
def bit (y : Block) : Math.F2 := y 0 0
theorem bit_onto : Surjective bit := fun b => ⟨fun _ _ => b, rfl⟩
def onBoth : (keyedOn X In e).tested.Player Prop := fun _ => sums (fun i => .inl (.inr (i = 0, 0))) fun _ => bit
def onHashes (x : In) : (keyedOn X In e).tested.Player Prop := fun pk =>
  sums ![.inl (.inl (.inl (.inl (.point pk.1)))), .inl (.inl (.inl (.inr (pk, x))))] (Fin.cons bit (Fin.cons bit finZeroElim))
/-- The same holds for the budget of the Ascon mode. -/
def BudgetQuantum : Prop := EachWorld fun X In e _ => ∀ x,
  (Budget (onBoth X In e) 1 1 0 1 1 0 0 ∧ Budget (onHashes X In e x) 1 1 0 1 1 0 0) ∧
    ∀ q d h q' n, ¬ Budget (onBoth X In e) q' 0 1 q d h n ∧ ¬ Budget (onHashes X In e x) q d h q' 0 1 n
theorem budgetQuantum : BudgetQuantum := fun Z Z' V V' X In e E _ _ _ _ x => by
  obtain ⟨s, -⟩ := E.start.support_nonempty
  have ne : ∀ c, Nonempty (Two (OnP (V := V) X In) (keyedOn X In e).tested.Reply c) := fun
    | .inl (.inl (.inl z)) => let ⟨r, _⟩ := (law X In z).support_nonempty; ⟨r⟩
    | .inl (.inl (.inr z)) => let ⟨r, _⟩ := (E.answer z s).support_nonempty; ⟨r.1⟩ | .inl (.inr _) => ⟨(0 : Block)⟩
    | .inr (.output _) | .inr (.peek _) => ⟨none⟩ | .inr (.act a) => a.elim
  have two := fun p => (Fin.forall_fin_two (p := p)).2
  exact ⟨⟨⟨fun _ => (sums_holds ..).1 fun _ => rfl, fun _ => (sums_holds ..).1 fun _ => rfl, fun _ => calls_sums fun _ => rfl⟩,
    ⟨fun _ => (sums_holds ..).1 (two _ ⟨rfl, rfl⟩), fun _ => (sums_holds ..).1 (two _ ⟨rfl, rfl⟩), fun _ => calls_sums (two _ ⟨rfl, rfl⟩)⟩⟩,
    fun q d h q' n => ⟨fun b => (sums_holds ..).2 ne (by simp) (fun _ => ⟨rfl, bit_onto⟩) _ _ _ (.inr rfl) (b.perm 0),
      fun b => (sums_holds ..).2 ne (by simp) (two _ ⟨⟨rfl, bit_onto⟩, rfl, bit_onto⟩) _ _ _ (.inr rfl) (b.hash 0)⟩⟩
end Vrf.Symmetric.AsconVrf
