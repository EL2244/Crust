import Vrf.Transparency.Statement.AsconSystem
import Vrf.Transparency.Statement.AesKeys
/-! # The proof system of the AES directory, at ref.py's parameters -/
noncomputable section
namespace Vrf.Transparency
open Common Fintype Vrf.Nizk Vrf.Vole Vrf.Core Nets Function
instance : Fintype (BitVec 128) := .ofEquiv _ spelled.symm
variable (K S : Type) [Field K] [Algebra F2 K] [Fintype S] [Nonempty S] {X : Type} (P : Block.Padding X Block)
theorem aesBacks : Backs (Block.labelling (S := S) aesPerm P) (Aes.keys K S P) := ⟨fun _ _ => .rfl, fun _ _ _ => rfl⟩
def aesRotate : Rotation (aesBacks K S P) where
  ok p k y := BlockRotates aesPerm ⟨k false, p.1.β⟩ ⟨k true, p.2.β⟩ y.1 y.2
  check :=
    { R := Bool × Place, W := Net.Used aesRotation, outs := 128, top := 40
      gates d := (0 :: (List.replicate 10 [288, 96, 192, 576]).flatten).getD d 0
      circuit p := Net.circuit _ _ aes_layered (p.1.β + p.2.β)
      row y := uncurry (cond · y.2 y.1)
      top_eq _ := (aes_shape _).1
      outs_eq _ := (List.length_map _).trans (by simp)
      gates_eq _ := (aes_shape _).2
      spec _ k y := aes_accepts _ k (cond · y.2 y.1) }
  flip _ := false
  exact p p' k k' y _ :=
    ((exact_block (fun _ => funext fun _ => CharTwo.add_self_eq_zero _) aesPerm ⟨k, p.β⟩ ⟨k', p'.β⟩).2.2 y.1 y.2).symm
/-- **Theorem 2 for the AES directory,** at ref.py's parameters, with separate hashes for each shape of proof.
A rotation takes at most `41ν + 648` rounds. -/
def Theorem2Aes : Prop := ∀ (X S : Type) [Fintype S] [Nonempty S] (P : Block.Padding X Block) (H : Env S fun _ => Block)
    (N : ℕ) [NeZero N] (c t ν D q n : ℕ) o e (cut : List (Block × Block) → List (List (Block × Block))),
  let F := padded 14 10 109 c t
  let J := (aesRotate F.G.K S P).jobs (ν := ν) o D
  let L := Block.labelling (S := S) aesPerm P
  let Γ := directory F e J
  let W := Block.world H P (directoryLaw F e J)
  ∀ A : Attacker _ X Block Block _ _ _ _ N, 0 < t → (∀ l, ∀ s ∈ cut l, s ⊆ l) → (∀ b, (run cut b A).Fits q n) →
  |W.Pr (L.real Γ (Prod.fst <$> run cut false A)) - W.Pr (L.real Γ (Prod.fst <$> run cut true A))| ≤
    2 * (N + 1) * ((D + 2) * zkErr F (41 * ν + 648) (q + n * (2 * c + 82 * ν + 92048)) n) + 4 * N / (2 ^ 128 - 1) +
    ∑ b, ∑ two, ∑ test, ∑ j : Fin N, |prp W (fun k x => pure (aesPerm k x))
      (Block.reduction P (L.teller Γ id Says.pubs two test j ((fun r => r.1 ∧ (two → r.2 = some j)) <$> run cut b A)))|
/-- **The audit of section 2** for the AES directory. -/
def AuditAes : Prop := ∀ (G X S Pk D N : Type) [Fintype S] [Nonempty S] (R : G → Type) (H : Env G R) (P : Block.Padding X Block)
    (c t ν m q p : ℕ) o e (pub : Pk → Block.Pub S Block) (T : Merkle.Tree Pk Block D N),
  let F := padded 14 10 109 c t
  let J := (aesRotate F.G.K S P).jobs (ν := ν) o m
  let L := Block.labelling (S := S) aesPerm P
  let Γ := directory F e J
  let W := rom H (directoryLaw F e J)
  let ε := (m + 2) * extErr F (41 * ν + 648) q 0 p
  (∀ B, Law.Calls Sum.isRight B q → Leaves (·.proofs.length ≤ p) B →
    Agreement.Twice.forks L pub T Γ W B ≤ ε + W.Pr ((·.isSome) <$> Agreement.Twice.finder L pub T Γ B)) ∧
  ∀ B, T.Apart → Law.Calls Sum.isRight B q → Leaves (·.proofs.length ≤ p) B →
    Agreement.Run.forks L pub T Γ W B ≤ ε + W.Pr ((·.isSome) <$> Agreement.Run.finder L pub T Γ B)
end Vrf.Transparency
