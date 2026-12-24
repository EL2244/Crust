import ThreeXors.IndependentFactors.Shifts.Hybrids.RevealedTablesFromKeys
import ThreeXors.IndependentFactors.Shifts.Reduction.EquationsOfWires

/-! # The circuit still works after the change of coins

The hybrid for the noise factors (Theorem 25.18) varies their selected candidates `ℓ`, and needs correct values on the
wires for every choice. This file checks that, as in the last paragraph of the proof of Lemma 27.13. Whenever `ℓ` is
blind to its windows, the values satisfy the equations of the circuit (`runs`) and of the branching programs of the
noise factors (`lane_runs`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift.Maps.Keys

open Pke.Keys Noise Finset Classical MvPolynomial

variable {S : Whole} {s : ℕ} {ε : ℝ} {μ : Maps S s ε} (k : μ.Keys) (f : S.Fixed) {ℓ : S.lanes.Live}

/-- The table of a sink is blind to its window. -/
theorem sinkTable_mem (φ : S.Sink) : k.sinkTable f φ ∈ Bl (φ.1.1.x.set S.σ) := by
  unfold sinkTable
  split_ifs
  exacts [one_mem_Bl, μ.final_mem _ _ _ _ _ φ.1]

/-- The values of the sinks, which are added to the tables f, do not depend on the candidates of the noise factors. -/
theorem sinkValue_ignores_candidates (ℓ : S.lanes.Live) :
    (S.D.sinkValue (k.sinkTable f) fun g => k.wval f ℓ g.1) =
      S.D.sinkValue (k.sinkTable f) fun g => k.wval f 0 g.1 := by
  -- A wire of a sink is a tree gate or the leaf of a final table, and neither reads `ℓ`.
  have same (φ : S.Sink) (a g) (h : S.sinkWire φ a = some g) : k.wval f ℓ g = k.wval f 0 g := by
    obtain ⟨⟨⟨ch, e, g' | s, fr, x⟩, hφ⟩, ne⟩ := φ
    · have side := (hφ.pay a).1
      rw [show g' a = some g from h] at side
      cases ch with
      | gate =>
        obtain ⟨⟨⟩⟩ | ⟨i, β, b, n, w, ⟨⟩⟩ := side
        rfl
      | tree j q => exact (ne j q rfl).elim
      | _ => exact side.elim
    · cases a <;> cases h
      rfl
  -- The same, for the wires as they are handed to the noise factors.
  have head (φ : S.Sink) (a) : ((S.D.head φ).wire a).elim 1 (fun g => k.wval f ℓ g.1) =
      ((S.D.head φ).wire a).elim 1 fun g => k.wval f 0 g.1 := by
    cases e : (S.D.head φ).wire a with
    | none => rfl
    | some g =>
      simp only [Option.pmap_eq_some_iff] at e
      obtain ⟨_, h, -, rfl⟩ := e
      exact same φ a _ h
  funext φ
  simp only [Lane.Data.sinkValue, Lane.Head.val, head]

variable (hℓ : ∀ u lam a, ℓ u lam a ∈ Bl (S.lanes.hwin (.inr u) lam a))
include hℓ

/-- The table decrypted at a leaf is blind to the window of the leaf. -/
theorem live_mem {l} (hl : S.IsLeaf l) : k.live f ℓ l ∈ Bl (S.leafWin l) := by
  cases l with
  | tree i β => exact Bl.mono (Ledger.ev_sym_mem _ _ _) (S.win_twin hl.1.chain.1 hl.2.le _).ge
  | fin =>
    simp only [live]
    split_ifs with hφ
    exacts [(f.W ⟨_, hφ⟩).2, zero_mem _]
  | lane c v lam a =>
    simp only [live]
    split_ifs with hc
    exacts [hℓ (⟨c, hc⟩, v) lam a, zero_mem _]

/-- So are the ciphertexts of the leaf. -/
theorem ct_mem (q : S.Tri) : k.ct f ℓ q ∈ Bl (S.leafWin q.1.1) := by
  unfold ct
  split_ifs
  exacts [add_mem (k.live_mem f hℓ q.2.1) (f.active.pad q), (f.v q).2]

/-- The ciphertexts and the values of the wires fit together: in particular, an active ciphertext is the value of its
leaf plus the one-time pad. -/
theorem values : S.Values f.c f.y k.roots (k.ct f ℓ) (k.wval f ℓ) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => k.live_mem f hℓ, fun _ _ _ _ => rfl, k.ct_mem f hℓ,
    fun _ e => ite_eq_left e⟩

/-- The values of the wires satisfy the equations of the circuit. -/
theorem runs : (S.wires S.Γ).Runs f.c (fun g => S.coef S.Γ (k.data f ℓ) g.1) fun g => k.wval f ℓ g.1 :=
  (k.values f hℓ).runs f.active

/-- The value of a wire is blind to its window. -/
theorem wval_mem {g} (hg : S.IsWire g) : k.wval f ℓ g ∈ Bl (S.wireWin g) := (k.runs f hℓ).val_mem ⟨g, hg⟩

/-- The branching programs of the noise factors compute the candidates `ℓ` and the values of the sinks, and the latter
are the same for every `ℓ`. -/
theorem lane_runs : Lane.Setting.Runs (T := S.lanes) f.c (S.D.sinkValue (k.sinkTable f) fun g => k.wval f 0 g.1) ℓ
    (k.tabs f ℓ) (k.vals f ℓ) :=
  k.sinkValue_ignores_candidates f ℓ ▸
    (k.values f hℓ).lane_runs f.active (k.sinkTable_mem f) fun u _ _ => dite_eq_left u.1.2

end Pke.IndependentFactors.Shift.Maps.Keys
