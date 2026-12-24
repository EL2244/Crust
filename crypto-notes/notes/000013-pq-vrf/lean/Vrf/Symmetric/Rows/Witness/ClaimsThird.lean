import Vrf.Symmetric.Rows.Quantum
/-! # Pins: a claim of uniqueness and two premises, written out -/
noncomputable section
namespace Vrf.Symmetric.Rows

section
open Classical Vrf.Core Vole Qrom Fintype AsconVrf
open Common hiding right
open Nizk (rom)
/-- RunningAnyKey. -/
theorem claims_running_any_key : ∀ (G : Type) (RG : G → Type) (E : Env G RG) (Γ : Gadget) d c b z co o n ε, Whole E →
  ∀ t (R : Direct RG t) C sa e y₀, R.Exact C (Size.dm d + 1) → Runs Γ d c b z → R.Binds E o n ε → let L := R.form Γ C d c z co sa
    AnyKey ((R.told Γ C d c z co sa (running (S := L.S) L.R L.X e) e rfl y₀).scheme.hashed Cipher.Dg).toVerifier (R.outer (rom E Pt.law))
      ((R.frame _).truth.hashed _) (unif _) fun e m => e.work ((m + 2) * nv L.S L.R) / 2 ^ 128 + e.work (n * m) * ε :=
  Top.runningAnyKey
/-- The premise Runs, field by field. -/
theorem claims_runs (Γ : Gadget) (d c b : ℕ) (s : Sizes) : Runs Γ d c b s ↔
    (Γ.τ, b, c) ∈ Count.sets ∧ (∀ i, Γ.n i + 1 = Count.depth Γ.τ b i) ∧ (∀ i, Γ.lead i) ∧ Γ.Exact ∧ card Γ.K = 2 ^ 128 ∧
      2 ^ 256 ≤ card s.D ∧ 2 ≤ d ∧ d * s.num * 2 ^ 128 ≤ s.den * 2 ^ b :=
  ⟨fun r => ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8⟩, fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩
/-- The premise Priced, field by field, and the error leanErr for each kind of effort. -/
theorem claims_priced : (∀ (Γ : Gadget) (d c b : ℕ) (s : Sizes), Priced Γ d c b s ↔
    (Γ.τ, b, c) ∈ Count.sets ∧ (∀ i, Γ.n i + 1 = Count.depth Γ.τ b i) ∧ (∀ i, Γ.lead i) ∧ Γ.Exact ∧ card Γ.K = 2 ^ 128 ∧
      card s.Salt = 2 ^ 256 ∧ card s.D = 2 ^ 256 ∧ 2 ≤ d ∧ d * s.num * 2 ^ 128 ≤ s.den * 2 ^ b) ∧
    ∀ (v m : ℕ) (e : Effort), leanErr v e m = if e matches .classical _ then
      1.03 * e.work ((m + 1) * v) / 2 ^ 128 + 7 * e.work ((m + 1) * v) ^ 2 / 2 ^ 256
    else e.work ((m + 2) * v) / 2 ^ 134 + Select.chainBound (e.work ((m + 2) * v)) (1 / 2 ^ 128) (2 ^ 256) 4 :=
  ⟨fun _ _ _ _ _ => ⟨fun r => ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8, r.9⟩, fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩,
    fun _ _ e => by cases e <;> rfl⟩
end
end Vrf.Symmetric.Rows
