import Vrf.Ring.Statement.Figures
/-! # Dishonest keys beside honest members, on the hashes and the calls of the code

With `CrowdCounts`, the counts of `RecutCrowd` give the calls of the programs that are named here. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ideal

/-- The attacker, with its hash queries answered from the model's oracles and its tags dropped. -/
def Scheme.recutCrowd {W : Ideal.World} {K X M V Y T : Type} (S : Scheme W K X M V) (β : Blocks S.RZ)
    (tag : S.St × S.C → S.Pf → Prog S.Z S.RZ T) {U : ℕ} (A : (S.recut β tag).Crowd U Y) : S.Crowd U Y := fun pk =>
  List.map (S.recutSub β tag) <$> β.spare ((A pk).via (S.recutForges β tag))
/-- On hashes that are cut and joined in another way, the attacker does no better than on the model. -/
def RecutCrowd : Prop := ∀ (W : Ideal.World) (K X M V Y T : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
    (S : Scheme W K X M V) (β : Blocks S.RZ) (tag : S.St × S.C → S.Pf → Prog S.Z S.RZ T) (U : ℕ) [∀ z, Countable (S.RZ z)]
    (A : (S.recut β tag).Crowd U Y), β.Exact S.ν → (∀ s π, NoDraw (tag s π)) → (∀ s, NoDraw (S.inst s).prog) →
  (S.recut β tag).real (Scheme.crowded _ A) ≤ S.real (S.crowded (S.recutCrowd β tag A)) ∧
  ∀ o i k a h v n m, (∀ s, (S.inst s).prog.Calls o i) → (∀ s π, (tag s π).Calls (fun _ => true) k) →
    A.Fits o a h v n m → (S.recutCrowd β tag A).Fits o (a + i * n) (2 * h + k * n) v n m
/-- **With the code's hashes.** The attacker hands in `m` proofs. Each counts as nv + 16 of its calls for hiding, and nv for extraction. -/
def CodedCrowd : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M Y : Type) [Fintype X] [Fintype Y] [Nonempty Y] (W₀ : Ideal.World), S.Small →
  ∀ (U : ℕ) (A : (S.coded ℓ X M W₀).Crowd U Y) (o) (a h v n m : ℕ), n ≤ 2 ^ 94 → A.Fits o a h v n m →
  let R := S.coded ℓ X M W₀; let nv := S.nv X M
  let h' : ℝ := h + m * (nv + 16); let N := h' + 2 * n * nv; let N' : ℝ := h + (n + m) * nv
  R.real (R.crowded A) ≤ zkErr h' n N + 2 * N ^ 2 / 2 ^ 256 + n * (S.whole X M).faker.stuck + extErr N' + N' ^ 2 / 2 ^ 256
    + coll R.F (R.crowdColl A) + prf R.F (R.crowdPrf A) + U / 2 ^ 160
/-- **The 4,428 B proof on the code's calls,** in numbers. -/
def CalledCrowd : Prop := ∀ (X M Y : Type) [Fintype X] [Fintype Y] [Nonempty Y] (W₀ : Ideal.World)
    (u : Code.setup.Outputs Code.lanes X M) (U : ℕ) (A : (Code.setup.called Code.lanes X M W₀ u).Crowd U Y) (o) (a h v n m : ℕ),
  n ≤ 2 ^ 94 → A.Fits o a h v n m →
  let C := Code.setup.called Code.lanes X M W₀ u; let R := Code.setup.coded Code.lanes X M W₀; let A' := R.recutCrowd _ _ A
  C.real (C.crowded A) ≤ figure 8 14 (2 * h) (n + m) + coll R.F (R.crowdColl A') + prf R.F (R.crowdPrf A') + U / 2 ^ 160

end Vrf.Ring
