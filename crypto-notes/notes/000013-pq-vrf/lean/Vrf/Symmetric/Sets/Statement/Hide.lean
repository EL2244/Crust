import Vrf.Vole.Statement.CipherHide
import Vrf.Symmetric.Statement.Secrecy
/-! # The AES trees hide under several parameter sets at once

The sets share both ciphers, and the hashes for coins, for the later digests and for challenges. One request makes a proof for each
set, so that all salts of a statement are new when its value is first shown. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vole Vole.Cipher Fintype
open Nizk (Asker)

/-- The parts of Cipher.Params, by set. trim reads a challenge from 128 bits. -/
structure Sets where
  (I St Y : Type) [fin : Fintype I] (tl dm nq nh : ℕ) (shown : St → Y) (G : I → Gadget) (c thr : I → ℕ) (Lane : I → Type)
  (quad : ∀ a, St → Fin nq → (Fin 128 ⊕ Fin tl → (G a).K) → (G a).K) (high : ∀ a, St → Fin nh → (Fin 128 ⊕ Fin tl → (G a).K) → (G a).K)
  (toK : ∀ a, Blk ≃ₗ[F2] (G a).K) (eno : ∀ a, (G a).E → ℕ) (sno : ∀ a, (G a).Spare → Fin 128)
  (lane : ∀ a, (G a).Leaves (Bits (Fin (c a))) → Fin 8 → Lane a) (trim : ∀ a, Blk →+ (G a).Chal)
attribute [instance] Sets.fin
namespace Sets
variable (F : Sets)
def P (a : F.I) : Params :=
  ⟨F.G a, F.tl, F.c a, F.dm, F.nq, F.nh, F.thr a, F.St, F.Y, F.Lane a, F.quad a, F.high a, F.shown, F.toK a, F.eno a, F.sno a, F.lane a⟩
/-- Salts, lanes and first digests belong to a set. The other points are common. -/
inductive Pt
  | salt (a : F.I) (s : F.St)
  | coins (σ : Dg) (δ : Blk)
  | lane (a : F.I) (x : F.Lane a)
  | first (σ : Dg) (d : Fin 8 → Dg) (a : F.I) (y : F.Y) (fix : (F.P a).S.Fix) (garbled : (F.P a).G.E → Bits (F.P a).S.Mask)
  | second (h : Dg) (α β : Fin 4 → Blk)
  | third (h : Dg) (a : Fin F.dm → Blk) (a0 : Blk)
  | delta (h : Dg) (i : Fin (2 ^ 32))
abbrev Pt.Ans {F : Sets} : F.Pt → Type | .delta .. => Blk | _ => Dg
instance (z : F.Pt) : Fintype z.Ans := by cases z <;> infer_instance
instance (z : F.Pt) : Nonempty z.Ans := by cases z <;> infer_instance
abbrev Z := F.Pt ⊕ Aes
abbrev V : F.Z → Type := Two Pt.Ans AesAns
def ideal : Env F.Z F.V := Core.beside (.random fun z => unif z.Ans) (Core.beside (Core.idealCipher Blk Blk) (Core.idealCipher Dg Blk))
variable {F} (a : F.I)
/-- The common point for a point of the set a, and how its answer is read. -/
@[reducible] def spot : Cipher.Z (F.P a) → F.Z
  | .inl (.salt s) => .inl (.salt a s) | .inl (.coins σ δ) => .inl (.coins σ δ) | .inl (.lane x) => .inl (.lane a x)
  | .inl (.first σ d y f g) => .inl (.first σ d a y f g)
  | .inl (.second h α β) => .inl (.second h ((F.toK a).symm ∘ α) ((F.toK a).symm ∘ β))
  | .inl (.third h b b0) => .inl (.third h ((F.toK a).symm ∘ b) ((F.toK a).symm b0))
  | .inl (.delta h i) => .inl (.delta h i) | .inr c => .inr c
def reading : (z : Cipher.Z (F.P a)) → F.V (spot a z) → Cipher.V (F.P a) z
  | .inl (.delta ..) => F.trim a
  | .inl (.salt _) | .inl (.coins ..) | .inl (.lane _) | .inl (.first ..) | .inl (.second ..) | .inl (.third ..) | .inr _ => id
/-- Code of the set a on the common oracles. -/
def inSet {α : Type} (p : Prog _ (Cipher.V (F.P a)) α) : Prog F.Z F.V α := p.via fun z => reading a z <$> call (spot a z)

/-! ## The simulator -/
abbrev Wide := Equiv.Perm Blk × (Fin (2 ^ 32) → Blk)
def narrow (p : Wide) : (faker (F.P a)).Plan := (p.1, fun i => F.trim a (p.2 i))
/-- The simulator of Theorem C, whose plan holds all 128 bits for each counter. -/
def wide : Faker (ops (F.P a)) :=
  { faker (F.P a) with
    Plan := Wide, plan := unif _, found := fun p => (faker _).found (narrow a p), install := fun p => (faker _).install (narrow a p) }
abbrev Kept := (ops (F.P a)).Made (wide a)
variable (F)
abbrev Wit := Bits (Fin 128 ⊕ Fin F.tl)
abbrev Proofs := (a : F.I) → Option (Proof (ops (F.P a)))
/-- The simulated proofs of a statement, and the uniform strings for their leaves and labels. -/
abbrev Batch := List (Σ a : F.I, Option (Kept a))
abbrev Pads := (Σ a, Ends (F.P a)) → Blk
variable {F a}
def Batch.proofs (l : F.Batch) : F.Proofs := fun a => (l.dlookup a).join.map (·.π)
def install (m : Kept a) : (z : F.Z) → Option (F.V z)
  | .inl (.delta h i) => if h = m.h then some (m.plan.2 i) else none
  | .inr (.inr (h, x)) => if h = m.h then some (Core.both m.plan.1 x) else none
  | _ => none
def guesses (p : F.Pads) (m : Kept a) : (Σ z, F.V z) → List Blk
  | ⟨.inl (.coins σ δ), v⟩ => (padded _).guess m.σ m.π (m.note, fun j => p ⟨a, j⟩) ⟨.inl (.coins σ δ), v⟩
  | ⟨.inr c, v⟩ => (padded _).guess m.σ m.π (m.note, fun j => p ⟨a, j⟩) ⟨.inr c, v⟩
  | _ => []
variable (F)
/-- **The joint system.** A query stands for at most t guesses in all. -/
def system (t : ℕ) : Nizk.System (fun s (w : F.Wit) => ∀ a, (F.P a).R.Holds (s, (), fun _ _ => ()) w) F.V F.Proofs Blk where
  prove s w := some <$> allD fun a => inSet a ((ops _).prove (s, (), fun _ _ => ()) w)
  verify s π := (decide <| ∀ a, · a = true) <$> all fun a => (π a).elim (pure false) fun π => inSet a ((ops _).verify s π)
  once := True
  σ := List (F.St × F.Batch) × List F.Pads
  start := ([], [])
  set u z := u.1.findSome? fun y => y.2.findSome? fun x => x.2.bind (install · z)
  simulate s u := match u.1.find? (·.1 = s) with
    | some y => pure (some y.2.proofs, u)
    | none => do
      let l : F.Batch ← Finset.univ.toList.mapM fun a => (⟨a, ·⟩) <$> inSet a ((ops _).fake (wide a) (s, (), fun _ _ => ()))
      pure (some l.proofs, (s, l) :: u.1, (← sample (unif _)) :: u.2)
  secret w := w ∘ .inl
  guess u z := ((u.1.zip u.2).flatMap fun y => y.1.2.flatMap fun x => x.2.elim [] fun m => (guesses y.2 m z).map (y.1.1, ·)).take t
  extract _ _ _ := none
/-- The checks of Theorem C: a salt of any set counts, and each proof is verified. -/
def wary : Watch F.V F.St F.Proofs := ⟨fun | .inl (.salt _ s) => [s] | _ => [], Bool, (F.system 0).verify⟩
/-- The premises of Theorem C hold for each set, with at most κ keys, v calls of the verifier and a chance ρ that no counter serves. -/
structure Ok (κ v : ℕ) (ρ : ℝ) : Prop where
  (finite : Finite F.Pt) (onto : ∀ a, Function.Surjective (F.trim a))
  (ok : ∀ a, (F.P a).Ok) (exact : ∀ a, (F.G a).Exact) (graded : ∀ a, (F.P a).R.Graded (F.dm + 1))
  (keys : ∀ a, keys (F.P a) ≤ κ) (calls : ∀ a, nvHide (F.P a) ≤ v) (stuck : ∀ a, (faker (F.P a)).stuck ≤ ρ)
end Sets
/-- Cipher.hideErr₂ with these bounds, for n proofs in all. -/
def setsErr (κ v : ℕ) (ρ : ℝ) (ν q n : ℕ) : ℝ := let N : ℝ := q + 3 * n * v
  n.choose (ν + 1) * κ ^ (ν + 1) / (2 ^ 128) ^ ν + n * ρ + n * 148 ^ 2 / 2 ^ 129 + 3 * ν * n * κ / 2 ^ 128 + (ν * N / 2 ^ 128) ^ 2 +
    12 * n * N / 2 ^ 256
/-- **Theorem C for several sets.** Each of n requests counts as one proof for each set, and a query still stands for 2ν guesses. -/
def SetsHide : Prop := ∀ (F : Sets) (κ v : ℕ) (ρ : ℝ) (ν : ℕ), F.Ok κ v ρ → 0 < ν →
  ∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : Asker RG F.V F.St F.Wit F.Proofs Prop) (q n : ℕ), B.Fits q n →
    (F.system (2 * ν)).slack (Core.beside E F.ideal) (F.wary.run B) ≤ setsErr κ v ρ ν q (n * card F.I)
end Vrf.Symmetric
