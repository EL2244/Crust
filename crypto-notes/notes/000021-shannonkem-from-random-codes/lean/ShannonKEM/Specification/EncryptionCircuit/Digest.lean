import ShannonKEM.GeneralForm.Bounds
import ShannonKEM.Background.Circuits.HashCalls
import ShannonKEM.GeneralForm.Circuits
/-! This file builds circuits for the specified digest, in which the public key and the ciphertext
are each hashed as a tree with eight leaves. Its main result, `digested`, shows that this digest
meets the cost bound `18 * h' + 516`, where `h'` is the cost of one query to the long hash. It also
shows that a digest computed by circuits without an oracle keeps its cost bound when the circuits
may query the long hash. -/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Scheme.Cca
open Classical Sum Transform
variable {B O J : Type} {lm h' : ℕ}
/-- A circuit without an oracle is also one that may query the long hash, at no greater cost. -/
theorem fixed (N : Program Empty Empty O J) : IsCircuit N → ∀ (ι : Type) (σ : J → ι), ∃ M : Program B (Fin 1088) O ι, IsCircuit M ∧ M.cost h' ≤ N.cost 1 ∧ ∀ G x m, M.run G x m = N.run id (x ∘ σ) m := by
  induction N with
  | out τ => exact fun _ _ σ => ⟨.out (σ ∘ τ), trivial, Nat.le_refl _, fun _ _ _ => rfl⟩
  | gate op a b N ih => exact fun p _ σ => (ih p _ (Option.map σ)).elim fun M q => ⟨.gate op (σ a) (σ b) M, q.1, Nat.succ_le_succ q.2.1, fun G x m => (q.2.2 ..).trans (congrArg (N.run id · m) (funext fun | none | some _ => rfl))⟩
  | load _ _ _ _ _ | store _ _ _ _ _ => exact False.elim
  | hash τ N ih => exact fun p _ σ => (ih p _ (Sum.elim nofun σ)).elim fun M q => ⟨M, q.1, Nat.le_succ_of_le q.2.1, fun G x m => (q.2.2 ..).trans (congrArg (N.run id · m) (funext fun | .inr _ => rfl))⟩
/-- A tree with eight leaves takes nine queries, and two gates for constants. -/
theorem nine {I I' O' : Type} (i0 : I) (T : HashTree B I' J) (π : I' → I) (σ : J → I) (ρ : O' → Fin 1088) :
    ∃ M : Program B (Fin 1088) O' I, IsCircuit M ∧ M.cost h' ≤ 9 * h' + 2 ∧ ∀ G x m, M.run G x m = T.value G (x ∘ π) (x ∘ σ) ∘ ρ := by
  have wired {A : Type} {W : Wires (LongHash B × (I → Bit))} {v} (q : HasV W v) (τ : B → A ⊕ Bit) : HasV W fun x => Sum.elim (v x) id ∘ τ := fun b => by
    show Has W fun x => Sum.elim (v x) id (τ b)
    cases τ b with | inl a => exact q a | inr c => exact .const c
  obtain ⟨M, a, b, c⟩ := Gates.Comp.top (h := h') (H := Prod.fst) (w := Prod.snd) (y := fun x : LongHash B × (I → Bit) => T.value x.1 (x.2 ∘ π) (x.2 ∘ σ) ∘ ρ) i0
    (.calls (fun l => wired (v := fun x => x.2 ∘ σ) (fun j => .inl ⟨σ j, rfl⟩) (T.leaf l)) fun _ up z =>
      .call (wired (v := fun x => Sum.elim (x.2 ∘ π) fun p : Fin 8 × Fin 512 => x.1 (Sum.elim (x.2 ∘ σ) id ∘ T.leaf p.1) (p.2.castLE (by decide))) (fun | inl i => up (.inl ⟨π i, rfl⟩) | inr p => z p.1 (p.2.castLE (by decide))) T.root) fun _ _ r => .out fun o => r (ρ o))
  exact ⟨M, a, by rw [Nat.card_fin] at b; omega, fun G x => c (G, x)⟩
variable (P : Encryption lm)
/-- The specified digest takes two such trees. The bound includes 512 gates for Relabel. -/
theorem spec (σ τ) : P.OracleDigestCost (fun _ G => G) (specifiedDigest P (B := B) σ τ) h' (18 * h' + 516) := by
  obtain ⟨M, a, b, c⟩ := nine (h' := h') (I := Fin 320 ⊕ P.Pk) (inl 0) σ nofun id fun i : Fin 512 => ⟨i, by omega⟩
  obtain ⟨N, x, y, z⟩ := nine (h' := h') (I := Fin 512 ⊕ Fin 320 ⊕ P.Pk ⊕ P.Ciphertext) (inl 0) τ inl (fun i => inr (inr (inr i))) fun i : Fin 448 => ⟨i, by omega⟩
  exact ⟨M, N, ⟨a, x⟩, by omega, fun _ G m => ⟨fun v => (c G v m).trans (funext fun i => congrArg (σ.value G · v _) (funext nofun)), fun v => z G v m⟩⟩
/-- A digest that fixed circuits compute keeps its cost in the game with the long hash. -/
theorem kept (via dig e) (q : P.DigestCost dig e) : P.OracleDigestCost (B := B) via (fun _ => dig) h' e :=
  let ⟨M, N, a, b, c⟩ := q; let ⟨M', x, y, z⟩ := fixed (B := B) (h' := h') M a.1 _ id; let ⟨N', x', y', z'⟩ := fixed (B := B) (h' := h') N a.2 _ id
  ⟨M', N', ⟨x, x'⟩, by omega, fun _ _ m => ⟨fun v => (z _ v m).trans ((c m).1 v), fun v => (z' _ v m).trans ((c m).2 v)⟩⟩
/-- So the games cover both kinds of digest. -/
theorem digested : DigestIsCovered := fun _ P _ _ => ⟨spec P, kept P⟩
end ShannonKEM.Scheme.Cca
