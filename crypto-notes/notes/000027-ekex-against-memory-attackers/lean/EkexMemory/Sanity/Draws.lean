import EkexMemory.Run.Numbers
import EkexMemory.Program.Moves
import EkexMemory.Size.Typical
import EKEX.Geometry.Frames
import EKEX.Run.Interpolation

/-! # The parties' random choices are those of the paper -/

namespace EkexMemory
open EKEX EKEX.Run
open scoped Finset

/-- A self-orthogonal code of the listed size has a frame of the length that Bob needs, and the last has one of four vectors for Alice. -/
theorem frames_exist {r : ℕ} (le : r ≤ eKEX402.last) {C : Code 53 (eKEX402.schedule.Coord r)}
    (size : SelfOrthogonal (eKEX402.schedule.hullDim r) C) :
    (∃ b : Fin (eKEX402.schedule.added r) → _, IsFrame C b) ∧ (r = eKEX402.last → ∃ b : Fin 4 → _, IsFrame C b) := by
  have large := (eKEX402_valid.schedule.2.1 r le).2.1
  refine ⟨Geometry.exists_frame size ?_ (by omega), fun last => Geometry.exists_frame size ?_ (by omega)⟩
  · simp only [Fintype.card_sum, Fintype.card_fin, Schedule.hullDim, Schedule.added, Schedule.length] at large ⊢
    omega
  · subst last
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; decide +kernel

/-- Headers, noise vectors and almost balanced strings exist. -/
theorem draws_exist :
    (∀ r ≤ eKEX402.last, ∃ Z : Code 53 (Fin (eKEX402.schedule.headerLength r)), SelfOrthogonal 24 Z) ∧
    (∃ e : Fin (eKEX402.n eKEX402.last) → 𝔽, (∀ i, lee (e i) ≤ 2) ∧ #{i | lee (e i) = 1} = eKEX402.ℓ₁ ∧ #{i | lee (e i) = 2} = eKEX402.ℓ₂) ∧
    ∃ a, eKEX402.AlmostBalanced a :=
  ⟨fun r le => exists_code (eKEX402_valid.schedule.2.1 r le).header_long, Threshold.exists_noise (by decide +kernel),
    Law.exists_of_pr_pos (unif _) (by linarith only [eKEX402_balanced])⟩

/-- Alice's polynomials pass through the bodies of all codes that she relays. -/
theorem bodies_exist {a : Fin eKEX402.runs → Bool} (balanced : eKEX402.AlmostBalanced a) (alice : Fin eKEX402.runs → AliceSecrets eKEX402.last)
    (bits : ∀ i, (alice i).bit = a i) (r : ℕ) {L : ℕ} (prescribed : Fin eKEX402.runs → Option (Fin L → 𝔽 × 𝔽))
    (relayed : ∀ i, (prescribed i).isSome → (alice i).script.relays (r + 1)) :
    ∀ body ∈ (interpolate (eKEX402.degree (r + 1)) prescribed).support,
      (∀ k, OnPolynomial (eKEX402.degree (r + 1)) fun i => body i k) ∧ ∀ i β, prescribed i = some β → body i = β := by
  have few : #{i | (prescribed i).isSome} ≤ 227 := by
    have total := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => a i = true
    have size : Fintype.card (Fin eKEX402.runs) = 400 := Fintype.card_fin _
    have bound : |2 * (#{i | a i} : ℤ) - (400 : ℕ)| ≤ 2 * (8 : ℕ) := balanced
    rw [Finset.card_univ, size] at total
    rw [abs_le] at bound
    have differ (i) (h : (prescribed i).isSome) : (eKEX402.last - (r + 1)).bodd ≠ a i := bits i ▸ bne_iff_ne.1 (relayed i h)
    cases h : (eKEX402.last - (r + 1)).bodd
    · have : #{i | (prescribed i).isSome} ≤ #{i | a i = true} :=
        Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => by simpa [h] using differ i hi)
      omega
    · have : #{i | (prescribed i).isSome} ≤ #{i | ¬a i = true} :=
        Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => by simpa [h] using differ i hi)
      omega
  choose f on agree using fun k => exists_onPolynomial (p := 53) (by decide) few fun j => (prescribed j).getD 0 k
  exact fun body => (Geometry.mem_support_uniformOn ⟨fun j k => f k j, on, fun i β h => funext fun k => by
    simpa [h] using agree k i (by simp [h])⟩).1

/-- Alice's code of each round before `r` has the dimension of the table. -/
def ListedSizes (S : Schedule) : ∀ r, S.Past 53 r → Prop
  | 0, _ => True
  | r + 1, m => ListedSizes S r m.1 ∧ 2 * (m.2.1.2.code.dim : ℤ) = S.length r + S.excess r

/-- The codes of a batch almost always have the listed dimensions. -/
theorem codes_have_listed_sizes : (eKEX402.protocol.batch.pr fun B => ¬∀ i, ListedSizes eKEX402.schedule 78 (B.messages i).1 ∧
    (B.messages i).2.1.2.code.dim = 4340 ∧ (B.messages i).2.2.1.code.dim = 4340 ∧ (B.messages i).2.2.2.1.code.dim = 1365) ≤ 1 / 2 ^ 80 := by
  have size {r} (le : r ≤ eKEX402.last) {β C} (body : eKEX402.schedule.HasBody (p := 53) r β C) :
      2 * (C.dim : ℤ) = eKEX402.schedule.length r + eKEX402.schedule.excess r := (eKEX402_valid.schedule.2.1 r le).dim_eq ⟨_, body⟩
  have past (r) (le : r ≤ 78) (m) (typical : eKEX402.schedule.TypicalPast r m) : ListedSizes eKEX402.schedule r m := by
    induction r with
    | zero => trivial
    | succ r ih => exact ⟨ih (by omega) _ typical.1, size (Nat.le_of_succ_le le) typical.2.1⟩
  refine (Law.pr_mono _ fun B => mt fun typical i => ?_).trans
    (eKEX402_valid.pr_atypical (by decide +kernel) draws_exist.2.2 (by decide +kernel))
  obtain ⟨earlier, offer, answer, cosets, -⟩ := typical.2 i
  have last := (size le_rfl offer).trans (by decide +kernel : _ = (8680 : ℤ))
  exact ⟨past _ le_rfl _ earlier, by omega, answer.trans (by decide +kernel), cosets.trans (by decide +kernel)⟩

namespace Dialogue
variable {F : Type} [Field F] [Fintype F]

/-- The number of coefficients has the geometric law of the paper, up to the cutoff `n`. -/
theorem pr_length_coefficients {ϱ : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) {l n : ℕ} (lt : l < n) :
    ((coefficients (F := F) ϱ n).pr fun u => u.length = l + 1) = (if l + 1 < n then 1 - ϱ else 1) * ϱ ^ l := by
  have step (n) (E : List F → Prop) : (coefficients (F := F) ϱ (n + 1)).pr E =
        ϱ * ((unif F).ex fun c => (coefficients ϱ n).pr fun u => E (c :: u)) + (1 - ϱ) * ((unif F).cond (· ≠ 0)).pr fun c => E [c] := by
      refine Eq.trans (Law.ex_congr (coin ϱ) (ψ := fun more => if more then (unif F).ex fun c => (coefficients ϱ n).pr fun u => E (c :: u)
        else ((unif F).cond (· ≠ 0)).pr fun c => E [c]) fun more => by cases more <;> rfl) (by rw [ex_coin h0 h1]; simp)
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    rw [step]
    obtain _ | l := l
    · obtain _ | n := n
      · simp [coefficients, Law.pr]
      · have : ((coefficients (F := F) ϱ (n + 1)).pr fun u => u = []) = 0 := by rw [step]; simp [Law.pr]
        simp [this]
    · simp [ih (Nat.lt_of_succ_lt_succ lt)]
      split_ifs <;> ring

/-- A later cutoff than `T / 2 + 3` would not change the numbers that are sent. -/
theorem cutoff_unseen (f : Form) (A : AliceKnows F) (B : BobKnows F) (v g copies asks : Bool) (start : F) (ϱ : ℝ) {n : ℕ} (le : f.T / 2 + 3 ≤ n) :
    let numbers (u : List F) := (List.range (f.T + 2)).map
      (exchange (fun i => if aliceSends f v i then alice f.T A g copies (newton u) else bob f.T B g asks) start)
    (coefficients ϱ n).map numbers = (coefficients ϱ (f.T / 2 + 3)).map numbers := by
  intro numbers
  let sent (e : ℕ → F) := exchange (fun i => if aliceSends f v i then alice f.T A g copies e else bob f.T B g asks) start
  have reads {e e' : ℕ → F} (same : ∀ k < f.T / 2 + 3, e k = e' k) : ∀ i < f.T + 2, sent e i = sent e' i := by
    intro i
    induction i with
    | zero => intro _; cases h : aliceSends f v 0 <;> simp [sent, exchange, h, alice, bob, same 1 (by omega)]
    | succ i ih =>
      intro lt
      have := ih (by omega)
      simp only [sent, exchange] at this ⊢
      rw [this]
      cases aliceSends f v (i + 1) <;> simp [alice, same ((i + 1) / 2 + 1) (by omega)]
  induction n, le using Nat.le_induction with
  | base => rfl
  | succ n le ih =>
    refine Eq.trans (Law.ext' fun φ => ?_) ih
    exact ex_coefficients_stable ϱ (ψ := fun e => φ ((List.range (f.T + 2)).map (sent e))) fun e e' same =>
      congrArg φ (List.map_congr_left fun i hi => reads (fun k lt => same k (lt.trans_le le)) i (List.mem_range.1 hi))

end Dialogue
end EkexMemory
