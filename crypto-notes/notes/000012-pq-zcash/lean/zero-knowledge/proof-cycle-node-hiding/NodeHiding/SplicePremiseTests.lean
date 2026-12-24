import NodeHiding.GenericSplicePremise
import Ledger.ShortPairedPlays
/-! Tests of the splice premise on 𝒢₂. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open PrunedLedger Hide KeyedHops NodeHiding
open scoped BigOperators
variable {U Q Z : ℕ} (P : Params) (S : Scheme ℕ) (N : ℕ) (H : Hash ℕ) {e e' : ℚ}

/-- idealSplice is not empty: it bounds the chance of a splice with real wallets, up to half the ledger's bound -/
theorem splice_moves (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (A : Adv2 U) (s) (h0 : 0 ≤ e)
    (k : A.Keeps Past.Admitted s ⟨[], [], [], false⟩) :
    let A' := sideHalting P True (fun _ => false) true s A ⟨[], [], [], [], [], []⟩
    One P S N H A' true Q Z e e' →
    realFixed P S N H (tbl Z).atom A' ≤ idealSplice P S N H Z A s + Z * (e + e' + 3 * Q / N) := fun o => by
  simpa only [realFixed, idealSplice, Bool.decide_eq_true] using one_hop P S hP hS hN _ (sideHalting_keeps P _ _ _ k) h0 o

/-- without splices ε_Y = 0 serves and Ledger gives LedgerSplice -/
theorem clean_premises (A : Adv2 U) (c : Clean A ⟨[], [], [], [], [], []⟩) :
    (∀ s, idealSplice P S N H Z A s = 0) ∧ (Ledger P S N H A Q Z e e' → LedgerSplice P S N H A Q Z e e') := by
  refine ⟨clean_zero P S A c, fun ⟨a, u, b, k, d, f, g, o⟩ => ⟨a, fun s => ⟨k s, fun x => ?_⟩⟩⟩
  rw [orSplice, sideHalting_clean P A _ c, sideHalting_false]
  exact ⟨u, b, d s, f s, g s x, o s⟩

/-- two payments, the second on a chain that holds the first -/
theorem clean_instance : Clean pairsStop ⟨[], [], [], [], [], []⟩ := by
  refine ⟨by simp [chains], fun r => ?_⟩
  cases r <;> try trivial
  refine ⟨by simp [chains], fun _ => ⟨by simp [chains, forms], fun r => ?_⟩⟩
  cases r <;> try trivial
  refine ⟨by simp [chains], fun r => ⟨fun cm ⟨ch, m, x, m', sp⟩ => sp.2 (0, x.2) ?_ ⟨rfl, rfl, rfl, rfl, rfl⟩,
    fun r => by cases r <;> trivial⟩⟩
  cases r <;> simp_all [chains, forms, Rec.after]
end NodeHiding.HidingResults
