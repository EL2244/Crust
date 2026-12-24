import Vrf.Ring.Statement.CountsHonest
import Vrf.Vole.Statement.Protocol
/-! # A ring VRF whose hashes are cut and joined in another way

Code may read two answers of the model from one hash, or one answer from several, and may leave bits unread. A proof may also
repeat some bits of a hash. An attacker on such a scheme is an attacker on the model. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Nizk

/-- The points of the model fall into blocks. The code makes `n b` calls for the block `b`, whose answers are the model's
answers in the block with a spare part. -/
structure Blocks {Z : Type} (V : Z → Type) where
  (B : Type) (n : B → ℕ) (U M E : B → Type)
  [finU : ∀ b, Fintype (U b)] [finM : ∀ b, Fintype (M b)] [finE : ∀ b, Fintype (E b)]
  [neU : ∀ b, Nonempty (U b)] [neM : ∀ b, Nonempty (M b)] [neE : ∀ b, Nonempty (E b)]
  split : ∀ b, (Fin (n b) → U b) ≃ M b × E b
  (home : Z → B) (model : (b : B) → Prog Z V (M b)) (read : (z : Z) → M (home z) → V z)
attribute [instance] Blocks.finU Blocks.finM Blocks.finE Blocks.neU Blocks.neM Blocks.neE
namespace Blocks
variable {Z α : Type} {V : Z → Type} (β : Blocks V)
/-- `model b` reads the points of its block with at most two calls, and its value is uniform. -/
structure Exact (ν : (z : Z) → PMF (V z)) : Prop where
  plain : ∀ b, NoDraw (β.model b)
  own : ∀ b, (β.model b).Calls (β.home · ≠ b) 0
  cost : ∀ b, (β.model b).Calls (fun _ => true) 2
  law : ∀ b, lazy ν (β.model b) (fun _ => none) = unif _
  reads : ∀ g z, β.read z (Vole.val g (β.model (β.home z))) = g z
/-- The code's calls and their answers. -/
abbrev Call := Σ b, Fin (β.n b)
abbrev Ans : β.Call → Type := fun y => β.U y.1
/-- An answer of the model, from the code's calls. -/
def run (z : Z) : Prog β.Call β.Ans (V z) :=
  (fun t => β.read z (β.split _ t).1) <$> each (β.n (β.home z)) fun j => call (R := β.Ans) ⟨β.home z, j⟩
/-- An answer of the code, from the model's oracles and an oracle for the spare parts. -/
def back (y : β.Call) : Prog (Z ⊕ β.B) (Two V β.E) (β.Ans y) := do
  let m ← up (β.model y.1)
  let e ← call (R := Two V β.E) (.inr y.1)
  pure ((β.split y.1).symm (m, e) y.2)
/-- The same, where `h` stands for the model's oracles. -/
def backBy {Q : Type} {R : Q → Type} (h : (z : Z) → Prog Q R (V z)) (y : β.Call) : Prog (Q ⊕ β.B) (Two R β.E) (β.Ans y) :=
  (β.back y).via fun | .inl z => up (h z) | .inr b => call (R := Two R β.E) (.inr b)
/-- The spare parts are private random oracles. -/
def spare {Q : Type} {R : Q → Type} (p : Prog (Q ⊕ β.B) (Two R β.E) α) : Prog Q R α := aside (fun _ => unif _) p
end Blocks

namespace Scheme
variable {W : Ideal.World} {K X M V Y B T α : Type} (S : Scheme W K X M V) (β : Blocks S.RZ)
  (tag : S.St × S.C → S.Pf → Prog S.Z S.RZ T)
/-- The prover adds `tag` to its proof, and the verifier checks it. The games with real proofs read no simulator and no
extractor, and this system has none. -/
@[reducible] def recut : Scheme W K X M V :=
  { S with
    Z := β.Call, Pf := S.Pf × T, RZ := β.Ans, ν := fun _ => unif _
    Γ := {
      prove s w := (S.Γ.prove s w >>= fun π => π.elim (pure none) fun π => (fun t => some (π, t)) <$> tag s π).via β.run
      verify s π := (do let ok ← S.Γ.verify s π.1; let t ← tag s π.1; pure (ok && decide (t = π.2))).via β.run
      once := False, same := S.Γ.same, σ := Unit, start := (), set _ _ := none, simulate _ u := pure (none, u)
      secret := S.Γ.secret, guess _ _ := [], extract _ _ _ := none }
    fresh := id, unset _ := rfl }
def recutAct : (c : Act W.Z β.Call X V) → Prog (Act W.Z S.Z X V ⊕ β.B) (Two (Act.Reply S Y B) β.E) (Act.Reply (S.recut β tag) Y B c)
  | .world z => up (S.act (.world z)) | .hash y => β.backBy (fun z => S.act (.hash z)) y
  | .out x v => up (S.act (.out x v)) | .show pk => up (S.act (.show pk)) | .coin => up (S.act .coin)
def recutSub (u : (S.recut β tag).Sub) : S.Sub := ⟨u.ring, u.x, u.m, u.v, u.π.1⟩
/-- The owner, with its hash queries answered from the model's oracles and its tags dropped. -/
def recutOwner (A : (S.recut β tag).Owner Y B) : S.Owner Y B :=
  show Prog _ _ _ from List.map (S.recutSub β tag) <$> β.spare (A.via (S.recutAct β tag))
variable {U : ℕ}
/-- The attacker's calls. The tag of a member's proof is computed again. -/
def recutAsk : (c : (S.recut β tag).Ask U) → Prog (S.Ask U ⊕ β.B) (Two (Ask.Reply S) β.E) (c.Reply _)
  | .world z => up (call (R := Ask.Reply S) (.world z))
  | .hash y => β.backBy (fun z => call (R := Ask.Reply S) (.hash z)) y
  | .value i x => up (call (R := Ask.Reply S) (.value i x))
  | .prove i root p x m => up do
    match ← call (R := Ask.Reply S) (.prove i root p x m) with
    | some (v, some π) =>
      let c ← S.base (up (S.inst ⟨root, x, m, v⟩).prog)
      (fun t => some (v, some (π, t))) <$> S.base (own (tag (⟨root, x, m, v⟩, c) π))
    | some (v, none) => pure (some (v, none))
    | none => pure none
def recutAttacker (A : (S.recut β tag).Attacker U α) : S.Attacker U α := fun pk => β.spare ((A pk).via (S.recutAsk β tag))
def recutForgery : (S.recut β tag).Forgery U → S.Forgery U
  | .ring g x m v π => .ring g x m v π.1 | .frame s π i x' => .frame s π.1 i x'
def recutForges : (c : (S.recut β tag).Ask U ⊕ X × V) → Prog ((S.Ask U ⊕ X × V) ⊕ β.B) (Two (Two (Ask.Reply S) fun _ => Y) β.E)
    (Two (Ask.Reply (S.recut β tag)) (fun _ => Y) c)
  | .inl c => (S.recutAsk β tag c).via fun
    | .inl c => up (up (call c)) | .inr b => call (R := Two (Two (Ask.Reply S) fun _ : X × V => Y) β.E) (.inr b)
  | .inr p => up (call (R := Two (Ask.Reply S) fun _ : X × V => Y) (.inr p))
def recutForger (A : (S.recut β tag).Forger U Y) : S.Forger U Y := fun pk =>
  S.recutForgery β tag <$> β.spare ((A pk).via (S.recutForges β tag))
end Scheme

/-- More accepted outputs do not spoil the goal. -/
def Goal.Grows {X V Y B : Type} (Φ : Goal X V Y B) : Prop := ∀ e l l', l ⊆ l' → Φ e l → Φ e l'
/-- **Keys made by the attacker.** The owner does no better than on the model, where its hash queries count twice. -/
def RecutAnyKey : Prop := ∀ (W : Ideal.World) (K X M V Y B T : Type) [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (β : Blocks S.RZ)
    (tag : S.St × S.C → S.Pf → Prog S.Z S.RZ T) (μ : PMF B) (A : (S.recut β tag).Owner Y B) [∀ z, Countable (S.RZ z)],
  β.Exact S.ν → (∀ s π, NoDraw (tag s π)) →
  let A' := S.recutOwner β tag A
  (S.recut β tag).surplus μ A ≤ S.surplus μ A' ∧ (∀ L, (S.recut β tag).wrong μ L A ≤ S.wrong μ L A') ∧
  (∀ Φ, Φ.Grows → (S.recut β tag).reaches μ Φ A ≤ S.reaches μ Φ A') ∧
  ∀ o a h q s n c, A.Fits o a h q s n c → A'.Fits o a (2 * h) q s n c
/-- **Honest members.** The real world is the model's, and a forger does no better. A tag costs `k` hash calls, and `i` calls
for the public data. -/
def RecutHonest : Prop := ∀ (W : Ideal.World) (K X M V Y T : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
    (S : Scheme W K X M V) (β : Blocks S.RZ) (tag : S.St × S.C → S.Pf → Prog S.Z S.RZ T) (U : ℕ) [∀ z, Countable (S.RZ z)],
  β.Exact S.ν → (∀ s π, NoDraw (tag s π)) → (∀ s, NoDraw (S.inst s).prog) →
  (∀ A, (S.recut β tag).real (U := U) A = S.real (S.recutAttacker β tag A)) ∧
  (∀ A : (S.recut β tag).Forger U Y, (S.recut β tag).real (Scheme.judged _ A) ≤ S.real (S.judged (S.recutForger β tag A))) ∧
  ∀ o i k a h v n, (∀ s, (S.inst s).prog.Calls o i) → (∀ s π, (tag s π).Calls (fun _ => true) k) →
    (∀ A : (S.recut β tag).Attacker U Prop, A.Fits o a h v n → (S.recutAttacker β tag A).Fits o (a + i * n) (2 * h + k * n) v n) ∧
    ∀ (A : (S.recut β tag).Forger U Y) q, A.Fits o a h v n q → (S.recutForger β tag A).Fits o (a + i * n) (2 * h + k * n) v n q
/-- **Completeness.** An honest proof fails no more often than on the model after twice the hash queries. -/
def RecutComplete : Prop := ∀ (W : Ideal.World) (K X M V T : Type) (S : Scheme W K X M V) (β : Blocks S.RZ)
    (tag : S.St × S.C → S.Pf → Prog S.Z S.RZ T) [∀ z, Countable (S.RZ z)] (ε : ℕ → ℝ), β.Exact S.ν → (∀ s π, NoDraw (tag s π)) →
  S.Γ.Complete S.ν ε → (S.recut β tag).Γ.Complete (S.recut β tag).ν fun q => ε (2 * q)

end Vrf.Ring
