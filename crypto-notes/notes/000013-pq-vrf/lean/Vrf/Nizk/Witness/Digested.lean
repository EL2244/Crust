import Vrf.Nizk.Proof.Along
import Vrf.Nizk.Statement.Digests
/-! # Statements that fix the system with hashes in two steps -/
noncomputable section
namespace Vrf.Nizk.Witness
open Classical Common
/-- One marked point for each bit. The inner hash reads the bit. -/
def twoStep : Digests fun _ : Bool => Bool where
  A := Bool
  D := Bool
  B := Unit
  F _ := Bool
  O _ := Bool
  k _ := 1
  ι := ⟨(·.2), fun _ => .refl _, fun ⟨_, _⟩ ⟨_, _⟩ e => congrArg _ e⟩
  parts _ p _ := p
/-- The new system runs the code of Γ through the two steps and keeps its rules. A query to the outer hash counts for the extractor
only after the inner query that gives its digest, and only at a point that is allowed. -/
def Digested : Prop := (∀ (S W Z P K : Type) (V : Z → Type) (rel : S → W → Prop) (Γ : System rel V P K) (δ : Digests V) own same,
    let Γ' := Γ.digested δ own same
    Γ'.once = Γ.once ∧ Γ'.same = same ∧ Γ'.secret = Γ.secret ∧ (∀ s w, Γ'.prove s w = (Γ.prove s w).via δ.run) ∧
    (∀ s π, Γ'.verify s π = (Γ.verify s π).via δ.run) ∧ (∀ s u, Γ'.simulate s u = (Γ.simulate s u).via δ.run) ∧
    (∀ L s, Γ'.extract L s = Γ.extract (δ.back (own s) L) s) ∧ ∀ u, (∀ a v, Γ'.guess u ⟨.inner a, v⟩ = []) ∧
      (∀ b d v, Γ'.guess u ⟨.outer b d, v⟩ = []) ∧ ∀ y v, Γ'.guess u ⟨.rest y, v⟩ = Γ.guess u ⟨y.1, v⟩) ∧
  ∀ p d v : Bool, let i : Σ y, twoStep.Ans y := ⟨.inner p, d⟩; let o : Σ y, twoStep.Ans y := ⟨.outer () fun _ => d, v⟩
    twoStep.run p = (call (R := twoStep.Ans) (.inner p) >>= fun d => call (R := twoStep.Ans) (.outer () fun _ => d)) ∧
    twoStep.back (fun _ => True) [o, i] = [⟨p, v⟩] ∧ twoStep.back (fun _ => True) [i, o] = [] ∧ twoStep.back (·.2 ≠ p) [o, i] = []
theorem digested : Digested := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩⟩, fun p d v => ⟨?_, ?_, dif_neg ?_, dif_neg ?_⟩⟩
  · refine (twoStep.ι.hash_e _ _ ⟨(), p⟩).trans ((id_map _).trans (congrArg (Prog.ask _) (funext fun d => ?_)))
    refine congrArg (fun x : Fin 1 → Bool => (Prog.ask (.outer () x) .ret : Prog twoStep.Pt twoStep.Ans Bool)) (funext fun j => ?_)
    exact Fin.cases rfl (fun i => i.elim0) j
  · have h : ∃ x : Bool, True ∧ ∀ _ : Fin 1, (⟨.inner x, d⟩ : Σ y, twoStep.Ans y) ∈ [⟨.inner p, d⟩] :=
      ⟨p, trivial, fun _ => List.mem_cons_self⟩
    refine (dif_pos h).trans (congrArg (fun x => [(⟨x, v⟩ : Σ _ : Bool, Bool)]) ?_)
    have := List.mem_singleton.1 (h.choose_spec.2 0)
    injection this with a; injection a
  · exact fun ⟨_, _, h⟩ => List.not_mem_nil (h (0 : Fin 1))
  · rintro ⟨x, n, h⟩
    have := List.mem_singleton.1 (h (0 : Fin 1))
    injection this with a; injection a with a; exact n a
end Vrf.Nizk.Witness
