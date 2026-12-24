import Vrf.Ring.Statement.Headline
import Vrf.Nizk.Statement.Digests
/-! # The Ascon ring VRF with the code's two long hashes

In Statement/Instance.lean the first hash reads the whole ring and the two hashed points, and the second reads all commitments.
The code hashes the ring to a digest and leaves the points out, and it hashes the commitments in eight lanes:

    h0 = Hash(Hash(ring), x, m, v, salt),    h1 = Hash(h0, Hash(0, h0, lane 0), …, Hash(7, h0, lane 7), first message). -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ascon Vrf.Vole Vrf.Ideal Vrf.Nizk

/-! ## Adversaries that use the world's public data -/
namespace Scheme
variable {W : Ideal.World} {K X M V α : Type} (S : Scheme W K X M V)
/-- The public data of the statement are not those that the tables `ω` give. -/
def Off (ω : W.Ω) (s : S.St × S.C) : Prop := s.2 ≠ (S.inst s.1).val ω
/-- The calls of the public oracles, answered from the tables `ω`. -/
def settleTry (ω : W.Ω) : (c : Try W.Z S.Z (S.St × S.C) S.Pf) → Trier W.R S.RZ (S.St × S.C) S.Wit S.Pf S.G (c.Reply W.R S.RZ S.Wit S.G)
  | .other z => pure (W.g ω z) | c => call c
def settleAsk (ω : W.Ω) : (c : Nizk.Ask W.Z S.Z (S.St × S.C) S.Wit) → Asker W.R S.RZ (S.St × S.C) S.Wit S.Pf (c.Reply W.R S.RZ S.Pf)
  | .other z => pure (W.g ω z) | c => call c
/-- Whatever the tables, each statement that is simulated or checked has their public data. -/
def ProperTrier (T : Trier W.R S.RZ (S.St × S.C) S.Wit S.Pf S.G α) : Prop := ∀ ω,
  Law.Calls (fun | .simulate s | .check s _ => decide (S.Off ω s) | _ => false) (T.via (S.settleTry ω)) 0
/-- The same for each statement whose proof is asked for. -/
def ProperAsker (B : Asker W.R S.RZ (S.St × S.C) S.Wit S.Pf α) : Prop := ∀ ω,
  Law.Calls (fun | .prove s _ => decide (S.Off ω s) | _ => false) (B.via (S.settleAsk ω)) 0
end Scheme
/-- The reductions of Theorem 1 to the proof system are proper. -/
def ReductionsProper : Prop := ∀ (W : Ideal.World) (K X M V Y B : Type) [Fintype Y] [Nonempty Y] (S : Scheme W K X M V),
  (∀ (β : PMF B) (A : S.Owner Y B), S.ProperTrier (S.extR β A)) ∧
  ∀ [Fintype K] [Nonempty K] (U : ℕ), (∀ A : S.Attacker U Prop, S.ProperAsker (S.zkR A)) ∧
    ∀ A : S.Forger U Y, S.ProperTrier (S.forgeExt A)

namespace Setup
variable (S : Setup)
/-- How the commitments are dealt to eight lanes, which together hold all of them. -/
structure Lanes where
  (L : Type) [fin : Fintype L] (lane : Fin 8 → S.G.Leaves S.Com → L)
  inj : ∀ c c', (∀ j, lane j c = lane j c') → c = c'
variable (ℓ : S.Lanes) (X M : Type)
/-- The oracles of Statement/Instance.lean. -/
abbrev Point := Pt (S := (S.whole X M).S) (S.whole X M).R (wholeSpace S.G (Wire S.c) Empty S.Seed S.Com 8 4 S.z S.P)
/-- What h0 reads beside the ring's digest, and what h1 reads beside the digests of the lanes. -/
abbrev Outside := (X × M × Block × S.z.Sent) ⊕ (S.z.Salt × (S.whole X M).S.Fix × (S.G.E → Bits (S.whole X M).S.Mask))
/-- The ring with the two points, or the commitments. -/
abbrev Front : S.Outside X M → Type | .inl _ => (Fin S.N → Block) × Block × Block | .inr _ => S.G.Leaves S.Com
abbrev Out : S.Outside X M → Type | .inl _ => S.z.Salt | .inr _ => S.z.D
def mark : (Σ b, S.Front X M b) → S.Point X M
  | ⟨.inl (x, m, v, r), p⟩ => .salt (⟨p.1, x, m, v⟩, p.2) r
  | ⟨.inr (σ, fix, garbled), c⟩ => .first none σ (c, fix, garbled) ()
/-- The inner hash reads a ring, or the number of a lane with h0 and the lane. -/
def digests : Digests (Pt.Ans : S.Point X M → Type) where
  A := (Fin S.N → Block) ⊕ Fin 8 × S.z.Salt × ℓ.L
  D := S.z.D
  B := S.Outside X M
  F := S.Front X M
  O := S.Out X M
  k | .inl _ => 1 | .inr _ => 8
  finO | .inl _ => inferInstance | .inr _ => inferInstance
  neO | .inl _ => inferInstance | .inr _ => inferInstance
  ι := {
    e := S.mark X M
    m | ⟨.inl _, _⟩ => .refl _ | ⟨.inr _, _⟩ => .refl _
    inj := by rintro ⟨⟨_, _, _, _⟩ | ⟨_, _, _⟩, p⟩ ⟨⟨_, _, _, _⟩ | ⟨_, _, _⟩, q⟩ h <;> (try (obtain ⟨_, _⟩ := p; obtain ⟨_, _⟩ := q)) <;> cases h <;> rfl }
  parts | .inl _, p, _ => .inl p.1 | .inr b, c, j => .inr (j, b.1, ℓ.lane j c)
/-- The proof system with the code's hashes. The extractor takes the points from the statement that it is given. -/
def codedSystem := (S.system X M).digested (S.digests ℓ X M)
  (fun s τ => ∀ s' r, S.mark X M τ = .salt s' r → s' = s) fun s s' => s.1 = s'.1
variable [Fintype X] (W₀ : Ideal.World)
/-- **The Ascon ring VRF with the code's hashes.** -/
def coded : Scheme (hashed W₀ (Option X) Block) KeyBits X M Block :=
  { S.scheme X M W₀ with
    Z := _, RZ := _, ν := (S.digests ℓ X M).law Pt.law, Γ := S.codedSystem ℓ X M
    fresh := id, unset := by rintro (_ | _ | _) <;> rfl, apart := fun _ _ h => h, guessed := fun _ => rfl }
end Setup

/-- **Lemma 2 for the code's hashes.** The inner hash adds N²/2^256. -/
def CodedExtracts : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M α : Type) [Fintype X] (W₀ : Ideal.World), S.Small →
  let C := S.coded ℓ X M W₀
  ∀ (T : Trier _ C.RZ (C.St × C.C) C.Wit C.Pf C.G α) (q n m : ℕ), C.ProperTrier T → T.Fits q n m →
    let N : ℝ := q + (n + m) * S.nv X M; C.Γ.simExt C.env T ≤ extErr N + N ^ 2 / 2 ^ 256
/-- **Lemma 1 for the code's hashes.** The inner hash adds N²/2^256 in each of the two worlds, and at most 16 calls to each routine. -/
def CodedHides : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World), S.Small →
  let C := S.coded ℓ X M W₀
  C.Γ.Lawful 4 (S.np X M + 16) (S.nv X M + 16) (S.nv X M + 16) ∧
  ∀ (B : Asker _ C.RZ (C.St × C.C) C.Wit C.Pf Prop) (q n : ℕ), C.ProperAsker B → B.Fits q n → n ≤ 2 ^ 94 →
    let N : ℝ := q + 2 * n * S.nv X M
    C.Γ.slack C.env B ≤ zkErr q n N + 2 * N ^ 2 / 2 ^ 256 + n * (S.whole X M).faker.stuck
/-- **Theorem 1, parts 1 and 2, for the code's hashes.** -/
def CodedAnyKey : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M Y B : Type) [Fintype X] [Fintype Y] [Nonempty Y] (W₀ : Ideal.World), S.Small →
  ∀ (β : PMF B) (A : (S.coded ℓ X M W₀).Owner Y B) (o) (a h q s n c : ℕ), A.Fits o a h q s n c →
  let R := S.coded ℓ X M W₀; let N : ℝ := h + n * S.nv X M; let ε := extErr N + N ^ 2 / 2 ^ 256
  R.surplus β A ≤ ε + coll R.F (R.collR β A) ∧ ∀ L : Labeller R.F,
    R.wrong β L A ≤ ε + com L (R.comR β A) ∧ ∀ Φ, R.reaches β Φ A ≤ trial β Φ (R.player L A) + ε + com L (R.comR β A)
/-- **Parts 3 and 4, for the code's hashes.** The judge's verification counts as nv + 16 calls of the forger. -/
def CodedHonest : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World), S.Small →
  ∀ (U : ℕ) (o) (a h v n : ℕ), n ≤ 2 ^ 94 →
  let R := S.coded ℓ X M W₀; let nv := S.nv X M; let stuck := n * (S.whole X M).faker.stuck
  (∀ A : R.Attacker U Prop, A.Fits o a h v n → let N : ℝ := h + 2 * n * nv
    |R.real A - R.ideal A| ≤ zkErr h n N + 2 * N ^ 2 / 2 ^ 256 + stuck
      + max (prf R.F (R.prfR A)) (prf R.F (R.prfR (R.flip A))) + U / 2 ^ 160) ∧
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (A : R.Forger U Y) (q : ℕ), Fintype.card Y = 2 ^ 256 → A.Fits o a h v n q →
    let N : ℝ := h + nv + 16 + 2 * n * nv; let N' : ℝ := h + (n + 1) * nv
    R.real (R.judged A) ≤ zkErr (h + nv + 16) n N + 2 * N ^ 2 / 2 ^ 256 + stuck + extErr N' + N' ^ 2 / 2 ^ 256
      + coll R.F (R.forgeColl A) + prf R.F (R.forgePrf A) + (q + 2) ^ 2 / 2 ^ 257 + U / 2 ^ 160

end Vrf.Ring
