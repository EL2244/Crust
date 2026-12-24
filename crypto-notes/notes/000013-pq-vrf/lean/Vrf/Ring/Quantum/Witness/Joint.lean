import Vrf.Ring.Quantum.Witness.Met
import Vrf.Ring.Quantum.MainIdeal
import Vrf.Ring.Cipher.MainHide
import Vrf.Ring.Cipher.Witness.Headline
import Vrf.Ring.Quantum.MainTrees
import Vrf.Ring.Quantum.Witness.Trees
/-! # The premises of the headlines against quantum queries hold together at the page's parameters -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Vrf.Ideal Vrf.Qrom Vrf.Vole Scheme Code Fintype
open Quantum (Tabled)

section
variable {W₀ : Ideal.World} {C : Scheme (hashed W₀ (Option In) Block) KeyBits In Bytes Block} (L : C.Listed)
/-- One query over the points `y`, and then a request for the output of member 0 of 1,024. -/
def seeks {α : Type} (y : Fin 2 → _) (v : ∀ i, C.Hashes (BitVec 256) (y i)) (f : Option (BitVec 256) → α) : L.Player (BitVec 256) 1024 α :=
  fun _ => probing (R := L.Reply) (.inl ∘ y) v (.ask (.inr (.output (0, empty))) fun r => .ret (f r))
/-- Players for each game, within each budget of `n ≥ 1` requests or claims. They query a point of the proof system's oracles and one
of the outer hash in superposition. Those of the kit are classical, and ask for a proof on a list of `N` keys. -/
def Beside (N : ℕ) : Prop := ∃ (k : Kit C) (y : Fin 2 → _) (v : ∀ i, C.Hashes (BitVec 256) (y i)), onProof (y 0) ∧ (y 1).isRight ∧
  let c : (L.vrf (BitVec 256)).Claim := (k.list k.u.v, k.u.x, k.u.m, some (k.u.v, k.u.π))
  let Fit {α : Type} (f : Option (BitVec 256) → α) := (∀ n, 0 < n → L.Within (seeks L y v f) 1 1 1 n) ∧
    ∀ o, Played Sum.isLeft o 1 1 1 1 (seeks L y v f) ∧ ∀ pk, Counted Sum.isLeft o 1 1 1 1 (seeks L y v f pk)
  (L.sub c).isSome ∧ Fit (· ≠ none) ∧ Fit (fun _ => c) ∧ Fit (fun _ => ((0 : Fin 1024), empty, c)) ∧
  (∀ n, 0 < n → L.Within (k.plays _ L id : L.Player (BitVec 256) _ _) 0 0 3 n) ∧
  (∀ pk, Leaves (·.2.1.length = N) (k.plays (BitVec 256) L (fun c => ((0 : Fin 1024), c.1, c.2.1, c.2.2.1, ())) pk)) ∧
  (let A := probing y v (.ret [c]); (∀ n, 0 < n → Core.Short n fun _ => A) ∧ Counted all all 1 1 1 0 A) ∧
  let A : L.QOwner (BitVec 256) Unit In := probing (.inl ∘ y) v (.ask (.inr (c.1, ())) fun x => .ret [(c.1, x, c.2.2)])
  (∀ n, 0 < n → Leaves (·.length ≤ n) A) ∧ Counted first first 1 1 1 0 A
theorem beside {N : ℕ} (h : N ≠ 0) (z : C.Z) (g : C.T.Ring) (π : C.Pf) (hL : (L.ring (.replicate N 0)).isSome) : Beside L N := by
  let y : Fin 2 → ((Option In ⊕ W₀.Z) ⊕ C.Z) ⊕ In × Block := ![.inl (.inr z), .inr (empty, 0)]
  let a : (c : _) → C.Hashes (BitVec 256) c := fun
    | .inl (.inl (.inl _)) => (0 : Block) | .inl (.inl (.inr w)) => W₀.g W₀.μ.support_nonempty.some w
    | .inl (.inr z) => (C.ν z).support_nonempty.some | .inr _ => 0#256
  have fit {α : Type} (f : Option (BitVec 256) → α) : (∀ n, 0 < n → L.Within (seeks L y (fun _ => a _) f) 1 1 1 n) ∧
      ∀ o, Played Sum.isLeft o 1 1 1 1 (seeks L y (fun _ => a _) f) ∧ ∀ pk, Counted Sum.isLeft o 1 1 1 1 (seeks L y (fun _ => a _) f pk) :=
    have c (o pk) : Counted Sum.isLeft o 1 1 1 1 (seeks L y (fun _ => a _) f pk) :=
      probing_counted _ _ (fun _ => rfl) ⟨Bool.toNat_le _, fun _ => trivial⟩
    have p (o) := (plays _ _ _ _ _ _ _ _ _ _).2.2.2.1 _ (c o 0)
    ⟨fun _ n => ⟨p _, fun _ => probing_calls _ _ (fun _ => rfl) ⟨n, fun _ => trivial⟩⟩, fun o => ⟨p o, c o⟩⟩
  refine ⟨⟨.inl none, z, ⟨g, empty, [], 0, π⟩, [0], .replicate N, 0, nofun, fun _ _ => List.mem_replicate.2 ⟨h, rfl⟩⟩, y, fun _ => a _,
    rfl, rfl, ?_, fit _, fit _, fit _, fun n hn => ⟨(plays _ _ _ _ _ _ _ _ _ _).2.2.1 _ fun _ => ?_, fun _ => ?_⟩,
    fun _ _ _ _ _ => List.length_replicate, ⟨fun _ n => probing_leaves _ _ n, probing_counted _ _ (fun _ => rfl) trivial⟩,
    fun _ n => probing_leaves _ _ fun _ => n, probing_counted _ _ (fun _ => rfl) ⟨le_rfl, fun _ => trivial⟩⟩
  · obtain ⟨g, e⟩ := Option.isSome_iff_exists.1 hL
    simp [Listed.sub, e]
  · exact ⟨show 1 ≤ 3 by omega, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨hn, fun _ => trivial⟩⟩⟩⟩
end

/-- **The headlines on the code's calls and in the suite Aes,** for a fresh salt of any length. -/
theorem headline_met (s : ℕ) (W₀ : Ideal.World) : (Code.salted s).Sized ∧ (Code.salted s).Narrow ∧ (aes s In Bytes).Binds ∧
    (aes s In Bytes).Counts (BitVec 108) ∧ 0 < (Code.salted s).z.counters ∧ ∃ u : (Code.salted s).Outputs (saltedLanes s) In Bytes,
    (∃ L : ((Code.salted s).called _ In Bytes W₀ u).Listed, L.ring = (table _ Block 1024).spelled ∧
      (∀ l v, (L.path l v).prog.Calls all 0) ∧ Beside L 1024) ∧
    ∃ L : ((aes s In Bytes).scheme u W₀).Listed, L.ring = (table _ Block 1024).spelled ∧ (∀ l v, (L.path l v).prog.Calls all 0) ∧
      Beside L 1024 := by
  obtain ⟨u⟩ := outputs_exist (Code.salted s) (saltedLanes s) In Bytes
  obtain ⟨a, b, c, -⟩ := codeBinds s In Bytes
  obtain ⟨⟨L, e, p⟩, -⟩ := coded_listed In Bytes W₀ (Code.salted s) (saltedLanes s)
  let π : Proof ((Code.salted s).whole In Bytes).ops :=
    ⟨0#s, 0, 0, ([] : List (BitVec 128)), fun _ => default, (), 0, (), fun _ => (), 0, 0, ⟨0, show 0 < 2 ^ 32 by omega⟩⟩
  have r : (L.ring (.replicate 1024 0)).isSome := by rw [e]; exact spelled_some List.length_replicate
  refine ⟨a, b, c, Top.codeCounts s In Bytes, show 0 < 2 ^ 32 by omega, u, ⟨⟨L.ring, L.keys, L.path, L.finds⟩, e, p _, ?_⟩,
    ⟨L.ring, L.keys, L.path, L.finds⟩, e, p _, ?_⟩
  · exact beside _ (by omega) ⟨.inner (.inl 0), ⟨0, Nat.one_pos⟩⟩ (0 : Fin 1024 → Block) (π, 0) r
  · exact beside _ (by omega) (.inr (.inl (0#128, true, 0#128))) (0 : Fin 1024 → Block) (π, 0) r


/-- A teller that queries two public oracles in superposition, asks for a value and tests the zero key, and a lister of one pair. -/
def Tellers (W : Ideal.World) (o : W.Z → Bool) : Prop := ∃ (y : Fin 2 → W.Z) (v : ∀ i, W.R (y i)), y 0 ≠ y 1 ∧ (∀ i, o (y i)) ∧
  (let D : Teller W Bit 1024 KeyBits (Option In) Block Prop := probing (fun i => .inl (.inl (y i))) v
      (.ask (.inr (.inl (0, some empty))) fun _ => .ask (.inr (.inr (0, 0))) fun t : Bool => .ret t);
    (∀ o', D.Fits o' 1 1 1 1 1) ∧ Law.Calls (Tell.off none) D 1) ∧
  ∀ o', Lists (W := W) (RG := Bit) (probing (.inl ∘ y) v (.ret [(some empty, (0 : Block))])) o' 1 1 1 0 1
theorem tellers {W : Ideal.World} {o : W.Z → Bool} (y : Fin 2 → W.Z) (v : ∀ i, W.R (y i)) (h : y 0 ≠ y 1) (m : ∀ i, o (y i)) : Tellers W o :=
  ⟨y, v, h, m, ⟨fun _ => ⟨probing_counted _ _ (fun _ => rfl) ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      probing_calls _ _ (fun _ => rfl) ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    probing_calls _ _ (fun _ => rfl) ⟨Bool.toNat_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩,
    fun _ => ⟨probing_counted _ _ (fun _ => rfl) trivial, probing_leaves _ _ le_rfl⟩⟩
theorem five_keys {k b : ℕ} (hk : k = 2 ^ 160) (hb : b = 2 ^ 320) : k * b ^ 2 * k.choose 5 ≤ b.descFactorial 5 := by
  refine Nat.le_of_mul_le_mul_left (c := Nat.factorial 5) ?_ (by decide)
  calc _ = k * b ^ 2 * k.descFactorial 5 := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ _ := by rw [hk, hb]; decide +kernel
/-- **The mode** at the page's sizes, with μ = 8, 1,024 members and ε = 2^-128, on an ideal permutation and on Ascon's own. -/
theorem ideal_met (W₀ : Ideal.World) : Function.Injective inMap ∧ PageSizes outMap ∧
    ((8 : ℕ) * (1024 : ℕ) / card KeyBits : ℝ) ≤ 1 / 2 ^ 128 ∧ (1 / Nat.card outMap.range : ℝ) ≤ 1 / 2 ^ 128 ∧
    card KeyBits * card Block ^ 2 * (card KeyBits).choose 5 ≤ (card Block).descFactorial 5 ∧
    Tellers (ideal W₀ (Option In) Block) onPerm ∧ Tellers (hashed asconWorld (Option In) Block) Sum.isRight := by
  obtain ⟨i, b, k, o⟩ := mapsSized
  refine ⟨i, ⟨b, k, o⟩, by rw [k]; norm_num, ?_, ?_,
    tellers (fun j => permCall (![0, 1] j)) (fun _ => (0 : Block)) (by simp [permCall]) fun _ => rfl,
    tellers (fun j => .inr (.inl (![0, 1] j))) (fun _ => (0 : Block)) (by simp) fun _ => rfl⟩
  · have := QIdeal.sizes outMap
    rw [k, o] at this; push_cast at this
    rw [show (Nat.card outMap.range : ℝ) = 2 ^ 128 by linarith]
  · exact five_keys k b

/-- Players under a root. They query a point of the proof system's oracles and a public one in superposition, and ask member 0 of 1,024
for an output. That of the kit is classical, and asks for a proof on a ring that repeats the member's key. -/
def Under {W : Ideal.World} {S : Scheme W KeyBits In Bytes Block} (L : S.Listed) : Prop :=
  ∃ (k : Kit S) (y : Fin 2 → _) (v : ∀ i, S.Hashes (BitVec 256) (y i)), onProof (y 0) ∧ onWorld all (y 1) ∧ (∀ a, (L.ring (k.list a)).isSome) ∧
  let c : (L.vrf (BitVec 256)).Claim := (k.list k.u.v, k.u.x, k.u.m, some (k.u.v, k.u.π))
  let Fit {α : Type} (f : Option (BitVec 256) → α) :=
    let B : L.Player (BitVec 256) 1024 α := fun _ => probing (R := L.Reply) (.inl ∘ y) v (.ask (.inr (.output (0, empty))) fun r => .ret (f r))
    Sends Sum.isLeft B 1 ∧ ∀ o, Played Sum.isLeft o 1 1 1 1 B
  Fit (· ≠ none) ∧ Fit (fun _ => c) ∧ Fit (fun _ => ((0 : Fin 1024), empty, c)) ∧
  let B : L.Player (BitVec 256) _ _ := k.plays _ L id
  Sends Sum.isLeft B 1 ∧ Played Sum.isLeft Sum.isLeft 1 0 0 3 B ∧ Played Sum.isLeft Scheme.onHash 1 0 0 1 B
theorem under {W : Ideal.World} {S : Scheme W KeyBits In Bytes Block} (L : S.Listed) {N : ℕ} (h : N ≠ 0) (w : W.Z) (z : S.Z) (g : S.T.Ring)
    (π : S.Pf) (hL : ∀ a, (L.ring (.replicate N a)).isSome) : Under L := by
  let a : (c : _) → S.Hashes (BitVec 256) c := fun
    | .inl (.inl w) => W.g W.μ.support_nonempty.some w | .inl (.inr z) => (S.ν z).support_nonempty.some | .inr _ => 0#256
  refine ⟨⟨w, z, ⟨g, empty, [], 0, π⟩, [0], .replicate N, 0, nofun, fun _ _ => List.mem_replicate.2 ⟨h, rfl⟩⟩,
    ![.inl (.inr z), .inl (.inl w)], fun _ => a _, rfl, rfl, hL, ?_⟩
  intro c Fit
  have fit {α : Type} (f : Option (BitVec 256) → α) : Fit f := ⟨fun _ => probing_calls _ _ (fun _ => rfl) ⟨le_rfl, fun _ => trivial⟩,
    fun _ => (plays _ _ _ _ _ _ _ _ _ _).2.2.2.1 _ (probing_counted _ _ (fun _ => rfl) ⟨Bool.toNat_le _, fun _ => trivial⟩)⟩
  exact ⟨fit _, fit _, fit _, fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => ⟨zero_le_one, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    (plays _ _ _ _ _ _ _ _ _ _).2.2.1 _ fun _ => ⟨show 1 ≤ 3 by omega, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    (plays _ _ _ _ _ _ _ _ _ _).2.2.1 _ fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩
end Vrf.Ring.Witness
