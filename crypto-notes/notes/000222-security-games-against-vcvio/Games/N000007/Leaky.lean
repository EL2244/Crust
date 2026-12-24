import Games.N000007.Bound
import Games.N000007.Shapes
/-! The signer of note 000007 that shows its rejected attempts, and the calls over a permutation. -/
namespace Games.N000007
open Games.Rational MlDsa MlDsa.Signer
attribute [local irreducible] MlDsa.hash List.mapM

theorem step_total {run : Exec} (h : ∀ e i, Total (run e i)) (w c) : Total (step run w c) := by
  cases c <;> simp only [step]
  · exact fun _ => trivial
  · exact And.intro (Skel.Dist.mass_unif (univ_ne _ fun _ => 0)) fun _ _ => total_map (h ..) _
  · split; exact total_map (h ..) _; trivial
  · split; exact total_map (h ..) _; trivial
  · trivial

theorem total_upTo {α : Type} {f : Nat → Orc α} (h : ∀ κ, Total (f κ)) (stops) : ∀ n κ, Total (Spec.upTo stops f n κ)
  | 0, _ => trivial
  | n + 1, _ => (h _).bind fun _ => total_ite trivial (total_map (total_upTo h stops n _) _)

open Classical in
/-- No step of the game with this signer stops the run, so `play_ofDice` and `weight_eq` apply to it. -/
theorem leaky_total (w c) : Total (step Leaky.exec w c) := by
  have mu (sk μ rnd) : Total (Leaky.signMu sk μ rnd) := by
    have pass (A s t μ ρ κ) : Total (Leaky.pass A s t μ ρ κ) :=
      Total.bind (by unfold Spec.mask; total) fun _ => (total_hash ..).bind fun _ => (total_ball _).bind fun _ => total_pure _
    exact (total_expandA _).bind fun _ => total_ite trivial <| (total_hash ..).bind fun _ =>
      (total_upTo (pass _ _ _ _ _) ..).bind fun _ => total_pure _
  refine step_total (fun e i => ?_) w c
  unfold Leaky.exec
  split
  · exact total_map ((total_hash ..).bind fun _ => (total_expandA _).bind fun _ => by total) _
  · have h := fun sk M rnd => (total_hash .shake256 ((List.drop 64 sk).take 64 ++ M) 64).bind fun μ => mu sk μ rnd
    refine total_ite (total_ite (mu ..) trivial) ?_
    first | exact h .. | exact total_ite trivial (h ..)
  · trivial

/-- Nor does a step on the binaries over a permutation, so `wins_perm` applies. -/
theorem perm_total {ι : Type} (B : ι → Processor.Binary Entry) (code k π x w c) : Total (step (Processor.resultsOn B code k π x) w c) :=
  step_total (run := Processor.resultsOn B code k π x) (fun _ _ => trivial) w c

/-- The game with this signer contains the standard game, with the same budgets. -/
theorem leaky_contains (quick strong : Bool) (D : Skel.Dist Seed) (B : Bytes → Faest.Prog ⟨XQ ⊕ Octets, Answer XQ Problems.Y Octets Bytes⟩ (Octets × Bytes))
    (q n : Nat) (hq : ∀ pk, (B pk).AtMost Sum.isLeft q) (hn : ∀ pk, (B pk).AtMost Sum.isRight n)
    (hl : ∀ pk, (B pk).AtMost (Sum.elim (fun _ => false) fun M => 2 ^ 31 < M.length) 0) :
    let A := Textbook.plays () quick fun pk => draws D (ofDice untag (B pk))
    value D strong (fun pk => ofDice untag (B pk)) ≤ succ (fun _ => Leaky.exec) strong A ∧
      A.Budget (·.1.isXof) q ∧ A.Budget (·.1.isMake) 1 ∧ A.Budget (·.1.isSign) n := by
  intro A
  have budget : ∀ (w : XQ ⊕ Octets → Bool) (w' : XQ ⊕ Octets × Seed → Nat) k pk, (∀ x, w' x = (w (x.map id Prod.fst)).toNat) →
      (B pk).AtMost w k → Budget w' (draws D (ofDice untag (B pk))) k := fun w w' k pk e h =>
    funext e ▸ draws_budget D _ _ _ (ofDice_atMost untag w _ _ h)
  have long (pk) : Budget Textbook.long (draws D (ofDice untag (B pk))) 0 := budget _ _ _ _ (by
    rintro (_ | m)
    · rfl
    · by_cases h : m.1.length ≤ 2 ^ 31
      · simp only [Textbook.long, Sum.elim_inr, Sum.map_inr, if_pos h, decide_eq_false (Nat.not_lt.2 h), Bool.toNat_false]
      · simp only [Textbook.long, Sum.elim_inr, Sum.map_inr, if_neg h, decide_eq_true (Nat.not_le.1 h), Bool.toNat_true]) (hl pk)
  have said (v : List Bytes) (r) : reply (v.map .reveal ++ [.reply r []]) = (r, []) := by
    induction v with
    | nil => rfl
    | cons a v ih => exact ih
  refine ⟨textbook_eq .. ▸ Pins.wins_le Orc.verify_noCoin (fun O M σ => verify_key M σ ▸ rfl) (fun O ξ => ?_) strong _ long,
    Nat.zero_add q ▸ Pins.plays_budget (·.1.isXof) Textbook.hashes _ q (fun pk => budget _ _ _ _ (by rintro (_ | _) <;> rfl) (hq pk))
      (fun _ => Nat.le_refl _) fun _ _ => Nat.le_refl _,
    Pins.plays_budget (·.1.isMake) _ _ 0 long (fun _ => Nat.le_refl _) fun _ _ => Nat.zero_le _,
    Nat.zero_add n ▸ Pins.plays_budget (·.1.isSign) Textbook.signs _ n (fun pk => budget _ _ _ _ (by rintro (_ | _) <;> rfl) (hn pk))
      (fun _ => Nat.le_refl _) fun _ _ => Nat.le_refl _⟩
  obtain ⟨r, l, a, -, b, c⟩ := (Proved.leakyShows O).1 (Problems.bytesOf ξ)
  refine ⟨r, _, a, c, b, fun _ M rnd _ => ?_⟩
  obtain ⟨r', v, a', -, c'⟩ := (Proved.leakyShows O).2 quick false M.nat _ (Problems.bytesOf rnd)
  exact ⟨r', _, a', c', congrArg Prod.fst (said ..)⟩

end Games.N000007
