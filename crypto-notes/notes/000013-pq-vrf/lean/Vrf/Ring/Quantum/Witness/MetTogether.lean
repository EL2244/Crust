import Vrf.Ring.Quantum.Witness.Joint
import Vrf.Ring.Quantum.MainTrees
/-! # The premises on inverse calls and for any form of ring hold together -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Vrf.Ideal Vrf.Qrom Vrf.Vole Scheme Code Fintype
open Quantum (Tabled)

/-- An attacker on extraction: one query over two points of the proof system's oracles, and one proof. -/
def Hands {W : Ideal.World} {K X M V : Type} (S : Scheme W K X M V) : Prop :=
  ∃ (y : Fin 2 → S.Z) (v : ∀ i, S.RZ (y i)) (c : S.St × S.Pf), y 0 ≠ y 1 ∧
    let B : S.Wide Bit _ := probing (.inr ∘ y) v (.ret [c]); Counted all Sum.isRight 1 1 1 0 B ∧ Leaves (·.length ≤ 1) B
theorem Liars.hands {W : Ideal.World} {K X M V : Type} {S : Scheme W K X M V} : Liars S → Hands S
  | ⟨y, v, _, c, h, _⟩ => ⟨y, v, c, h, probing_counted _ _ (fun _ => rfl) trivial, probing_leaves _ _ le_rfl⟩
/-- **Inverse calls,** for the Ascon table at the setup of the code. A program queries a leaf and an inverse call in superposition, with no other
oracles and with others that it leaves unasked. Extraction has its premises, and an attacker with one query and one proof. -/
theorem inverse_met (W₀ : Ideal.World) :
    (let F := setup.whole In Bytes;
      Nonempty (F.Seed ↪ F.Com) ∧ ∃ (y : Fin 2 → _) (v : ∀ i, WithInverse F (y i)), (y 0 matches .inl (.leaf ..)) ∧ (y 1).isRight ∧
        Counted Qrom.all Qrom.all 1 1 1 0 (probing y v (.ret ())) ∧
        Counted Qrom.all onMiddle 1 1 1 0 (probing (R := Two W₀.R (Two (WithInverse F) Bit)) (fun i => .inr (.inl (y i))) v (.ret ()))) ∧
    setup.Small ∧ Hands (setup.scheme In Bytes W₀) := by
  refine ⟨?_, small, ?_⟩
  · intro F
    have s := small
    let y : Fin 2 → Pt F.R F.X ⊕ Inverse F.ops := ![.inl (.leaf 0#256 ⟨0, s.groups⟩ 0 0#128), .inr (0#256, ⟨⟨0, s.groups⟩, 0⟩, 0#256)]
    let a : (c : _) → WithInverse F c := fun | .inl z => (Pt.law z).support_nonempty.some | .inr _ => 0#128
    exact ⟨Function.Embedding.nonempty_of_card_le (s.seed.trans_le ((Nat.pow_le_pow_right two_pos (by omega)).trans_eq s.com.symm)),
      y, fun _ => a _, rfl, rfl, probing_counted _ _ (fun _ => rfl) trivial, probing_counted _ _ (fun _ => rfl) trivial⟩
  · let π : Proof (setup.whole In Bytes).ops := ⟨0#128, 0, 0, ([] : List (BitVec 128)), fun _ => default, (), 0, (), fun _ => (), 0, 0, ⟨0, by decide⟩⟩
    exact (liars (setup.scheme In Bytes W₀) ![.one 0#256, .chi 0#256] ⟨fun _ => 0, empty, [0], 0⟩ (⟨fun _ => 0, empty, [], 0⟩, π) nofun nofun).hands

/-- **Any form of ring,** at the same table, which is its own root: extraction and stray paths have bounds, the scheme has its counts of calls,
and there are owners and players. -/
theorem root_met (W₀ : Ideal.World) : let S := setup.scheme In Bytes W₀; let v := setup.nv In Bytes
    ∃ L plain opens tabled, let T : Rooted .. := ⟨S, L, setup.opener In Bytes W₀, .random Pt.law, v, leafCount setup.G, plain, opens, tabled⟩
      L.ring = (table _ Block 1024).spelled ∧ T.O.Extracts T.E₀ (openErr v) ∧ (∀ B, qstray S.T (T.O.side (Y := BitVec 256) T.E₀) B ≤ 0) ∧
      (∀ o, T.S.Costs o 1 2 0 0 ∧ ∀ l v, (L.path l v).prog.Calls o 0) ∧ Nonempty (T.S.St × T.S.Pf) ∧ Hands T.S ∧
      Owners L (BitVec 256) ∧ Under L := by
  intro S v
  obtain ⟨⟨L₀, e, p⟩, -⟩ := coded_listed In Bytes W₀ setup lanes
  let L : S.Listed := ⟨L₀.ring, L₀.keys, L₀.path, L₀.finds⟩
  have full (a : Block) : (L.ring (.replicate 1024 a)).isSome := by
    show (L₀.ring _).isSome = true; rw [e]; exact spelled_some List.length_replicate
  have op := wiredOpens setup In Bytes W₀ small
  let π : Proof (setup.whole In Bytes).ops := ⟨0#128, 0, 0, ([] : List (BitVec 128)), fun _ => default, (), 0, (), fun _ => (), 0, 0, ⟨0, by decide⟩⟩
  exact ⟨L, ⟨fun _ _ _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, (asconHides setup In Bytes small).1.plain⟩,
    op.1, Quantum.Lifting.tabled_random .., e, op.2, fun B => (qStrays _ _ _ _ _ _ B).le, fun o => ⟨(request_met W₀ o).2.1, p o⟩,
    ⟨⟨fun _ => 0, empty, [], 0⟩, π⟩, (inverse_met W₀).2.2,
    owners L (.one 0#256) (w := .inl none) (w' := .inl (some empty)) nofun _ empty [] 0 π (full 0),
    under L (by omega) (.inl none) (.one 0#256) (0 : Fin 1024 → Block) π full⟩
end Vrf.Ring.Witness
