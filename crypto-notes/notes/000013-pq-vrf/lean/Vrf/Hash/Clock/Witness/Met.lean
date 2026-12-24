import Vrf.Hash.Clock.Main
import Vrf.Hash.ChainTree.Witness.Met
import Vrf.Hash.Secrecy.Witness.Met
/-! # Two accepted outputs under a hash with collisions, and attackers that the bound on secrecy covers -/
noncomputable section
namespace Vrf.Hash.Clock.Witness
open Classical Common Vrf.Hash.ChainTree.Witness
/-- Hashes that show the secret in an output and are 0 elsewhere. -/
def flat {Msg : Type} : Joined.Spot Msg → Node | .inl (.output _ _ _ x _) => x | _ => 0
def flatTable {Msg : Type} : JoinedTable.Spot Msg → Node | .inl (.output _ _ _ x _) => Fin.append x (0 : Half) | _ => 0
/-- Under these hashes each secret is accepted with its own output, above the signing keys, at each shape and position. -/
theorem twice (Msg : Type) : (∀ (s : ChainTree.Shape) p (m : Msg) x,
      Joined.verify (M := Id) flat s 0 p m (x, 0, List.replicate s.h 0) = some x) ∧
    (∀ h c (m : Msg) x, JoinedTable.verify (M := Id) flatTable h 0 c m (x, 0, List.replicate h 0) = some (Fin.append x (0 : Half))) ∧
    (0 : Node) ≠ 1 ∧ Fin.append (0 : Half) (0 : Half) ≠ Fin.append (1 : Half) (0 : Half) :=
  ⟨fun _ _ _ _ => if_pos ⟨List.length_replicate, climb_zero (fun _ _ _ _ => rfl) ..⟩,
    fun _ _ _ _ => if_pos ⟨List.length_replicate, climb_zero (fun _ _ _ _ => rfl) ..⟩, ne01, fun h => absurd (congrFun h 0) (by decide)⟩
theorem least_const {s : Shape} {Msg : Type} {y : Node} (f : s.c.Fits (s.c.read y)) (k r t) (m : Msg) :
    least (M := Id) (s := s) (fun _ => y) k r t m ≠ none := by
  rw [least_id, Ne, pick_none]; exact fun h => h ⟨0, Nat.two_pow_pos _⟩ f
theorem releases (s : Shape) (Msg : Type) (x : Node) (m : Msg) (y : Node) (fits : s.c.Fits (s.c.read y)) : let g (_ : Point s Msg) := y
    let u := after g (keygen (M := Id) g x).2 []; u.now < s.N ∧ ∃ σ, (sign (M := Id) g u m).1 = some σ := by
  intro g u
  refine ⟨(Nat.zero_mul _).trans_lt (Nat.mul_pos s.R_pos s.hw.1), ?_⟩
  have h := serves s Msg g x 0 [] [some m] s.R_pos (by simp) s.hw.1
  have z (l : List (Entry s)) (t) : l.takeWhile (fun e => least (M := Id) g e.1 e.2.2 t m = none) = [] := by
    cases l; exacts [rfl, List.takeWhile_cons_of_neg fun h => least_const fits _ _ _ _ (of_decide_eq_true h)]
  have h : (sign (M := Id) g u m).1.toList.length = min 1 (s.m - (0 + (u.keys.takeWhile _).length)) := (Nat.zero_add _).symm.trans h
  rw [z] at h
  cases e : (sign (M := Id) g u m).1 with
  | some σ => exact ⟨σ, rfl⟩
  | none => rw [e] at h; have := s.m_pos; simp only [Option.toList, List.length_nil] at h; omega
/-- Both kinds of chains have digits that fit. -/
theorem digitsFit : Chains.bytes.Fits (fun i => .ofNat _ (if i.1 < 8 then 255 else 0)) ∧
    Chains.long.Fits fun i => .ofNat _ (if i.1 < 6 then 1023 else if i.1 = 6 then 511 else 0) := by decide +kernel
/-- With either kind of chains, under some constant hash a new owner releases a signature on each message. -/
theorem signs (s : Shape) (h : s.c = .bytes ∨ s.c = .long) : ∃ y : Node, ∀ (Msg : Type) (x : Node) (m : Msg), let g (_ : Point s Msg) := y
    let u := after g (keygen (M := Id) g x).2 []; u.now < s.N ∧ ∃ σ, (sign (M := Id) g u m).1 = some σ :=
  h.elim (fun h => ⟨fun i => if i.1 < 8 then 255 else 0, fun _ _ _ => releases s _ _ _ _ (by rw [h]; decide +kernel)⟩) fun h =>
    ⟨fun i => if i.1 < 7 then 255 else if i = 7 then 247 else if i = 8 then 252 else 0,
      fun _ _ _ => releases s _ _ _ _ (by rw [h]; decide +kernel)⟩
/-- 2^40 chain trees of 1,024 chains of length 1,024 above signing keys, with corruption. -/
abbrev trees := Joined.system (.refl (Joined.Spot Bytes)) ⟨10, 1024, by decide, by decide⟩ (fun (_ : Fin (2 ^ 40)) _ => 0) true
open Secrecy.Witness in
/-- An attacker and a tester with one hash and one request meet the premises at these sizes, with δ = 2^-196. -/
theorem atPage : ((2 ^ 40 : ℕ) * 2 ^ 10 * (1024 : ℕ) / 2 ^ 256 : ℝ) ≤ 1 / 2 ^ 196 ∧
    Delay.Plays Sum.isLeft 0 0 1 (compares trees (.inl (.step 0)) (0, (0, ⟨0, by decide⟩), []) id) ∧
    Delay.Plays Sum.isLeft 0 0 1 (tests trees (.inl (.step 0)) (0, (0, ⟨0, by decide⟩), []) id) := ⟨by norm_num, covered.2 ..⟩
end Vrf.Hash.Clock.Witness
