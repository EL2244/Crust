import Fips.Sign
import Signer.Game
import Games.Rational.Dice
/-! ML-DSA as note 000007 transcribes it, as a signature scheme. -/
namespace Games.N000007
open Games.Rational MlDsa MlDsa.Signer
open Problems (Y bytesOf unifT)

/-- Algorithms 6 to 8 of FIPS 204 with rnd drawn from `D`: uniform for hedged signing, zero for deterministic signing.
An algorithm that reaches a bound of its loops gives empty strings, or refuses. ML-DSA-87 refuses the empty message. -/
noncomputable def scheme (D : Dist Seed) : Scheme XQ Y Octets Bytes Bytes Bytes where
  keygen := .coin (unifT Seed) fun ξ => (Fips.keyGen (bytesOf ξ)).map (·.getD ([], []))
  sign _ sk M := .coin D fun rnd => (Fips.sign sk M.nat (bytesOf rnd)).map (·.getD [])
  verify pk M σ := if ∀ b ∈ σ, b < 256 then (Fips.verify pk M.nat σ).map (· = some true) else .ret false

/-- The chance of a forgery in the standard game. -/
noncomputable def value (D : Dist Seed) (strong : Bool) (A : Forger XQ Y Octets Bytes Bytes) : Rat :=
  chance (FinSum.univ Y) ((scheme D).forge (fresh strong) A)

theorem total_map {Q A α β : Type} {T : Prog Q A α} (h : Total T) (f : α → β) : Total (T.map f) := h.bind fun _ => trivial
theorem total_pure {α : Type} (a : α) : Total (pure a : Orc α) := trivial
theorem total_mapM {α β : Type} {f : α → Orc β} (h : ∀ a, Total (f a)) (l : List α) : Total (l.mapM f) := by
  have : ∀ acc, Total (List.mapM.loop f l acc) := by
    induction l with
    | nil => exact fun _ => trivial
    | cons a l ih => exact fun _ => (h a).bind fun _ => ih _
  exact this []
theorem total_hash (d x n) : Total (hash d x n) := (total_mapM (f := fun j => .ask (d, x, j) .ret) (fun _ _ => trivial) _).bind fun _ => trivial
theorem total_ite {α : Type} {c : Prop} [Decidable c] {a b : Orc α} (ha : Total a) (hb : Total b) : Total (if c then a else b) := by
  split <;> assumption

attribute [local irreducible] MlDsa.hash List.mapM
/-- Follows the text of a program without coins. -/
macro "total" : tactic => `(tactic| repeat' first
  | exact trivial | exact total_hash .. | assumption | refine total_mapM (fun _ => ?_) _ | refine total_ite ?_ ?_
  | refine Total.bind ?_ fun _ => ?_)

theorem total_expandA (ρ) : Total (Fips.expandA ρ) := by unfold Fips.expandA OnLists.expandA OnLists.rejNTTPoly; total
theorem total_ball (c) : Total (Fips.sampleInBall c) := by unfold Fips.sampleInBall OnLists.sampleInBall; total
theorem total_keyGen (ξ) : Total (Fips.keyGen ξ) :=
  (total_hash ..).bind fun _ => (total_expandA _).bind fun _ => Total.bind (by unfold Fips.expandS; total) fun _ => by total
theorem total_pass (A s₁ s₂ t₀ μ ρ κ) : Total (Fips.pass A s₁ s₂ t₀ μ ρ κ) := by
  unfold Fips.pass
  refine Total.bind (by unfold Fips.expandMask; total) fun _ => (total_hash ..).bind fun _ => (total_ball _).bind fun _ => ?_
  refine total_ite trivial ?_
  dsimp only
  with_reducible refine total_ite (total_pure _) (total_pure _)
theorem total_passes {f} (h : ∀ κ, Total (f κ)) : ∀ n κ, Total (Fips.passes f n κ)
  | 0, _ => trivial
  | n + 1, κ => (h κ).bind fun r => by
    split
    · exact total_passes h n _
    · trivial
theorem total_signMu (sk μ rnd) : Total (Fips.signMu sk μ rnd) :=
  (total_expandA _).bind fun _ => total_ite trivial <| (total_hash ..).bind fun _ => total_passes (total_pass _ _ _ _ _ _) _ _
theorem total_sign (sk M rnd) : Total (Fips.sign sk M rnd) := by
  have h := (total_hash .shake256 ((sk.drop 64).take 64 ++ M) 64).bind fun μ => total_signMu sk μ rnd
  first | exact h | exact total_ite trivial h  -- ML-DSA-87 refuses the empty message
theorem total_verify (pk M σ) : Total (Fips.verify pk M σ) := by
  unfold Fips.verify OnLists.verify
  repeat with_reducible refine total_ite (total_pure _) ?_  -- ML-DSA-87 refuses the empty message
  generalize Standards.Fips204.pkDecode _ = x, Standards.Fips204.sigDecode _ = y
  obtain ⟨_, _⟩ := x; obtain ⟨_, _, _⟩ := y
  dsimp only
  split
  · exact (total_expandA _).bind fun _ => (total_hash ..).bind fun _ => (total_hash ..).bind fun _ => (total_ball _).bind fun _ =>
      total_ite trivial ((total_hash ..).bind fun _ => trivial)
  · trivial

theorem univ_ne (α : Type) [FinSum.FinT α] (a : α) : FinSum.univ α ≠ [] := List.ne_nil_of_mem (FinSum.mem_univ a)

theorem total {D : Dist Seed} (h : D.mass = 1) : (scheme D).Total where
  keygen := And.intro (Skel.Dist.mass_unif (univ_ne _ fun _ => 0)) fun _ _ => total_map (total_keyGen _) _
  sign _ _ _ := And.intro h fun _ _ => total_map (total_sign ..) _
  verify _ _ _ := total_ite (total_map (total_verify ..) _) trivial

end Games.N000007
