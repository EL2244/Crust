import Shared.Probability.Triangular
import ShannonKEM.Quantum.Simulation.HashQuery
/-!
# Five random functions from one

A run needs the matrix that recombines its input, the hash function, the pads for the tags, the final hash
function and the uniform keys. It reads them from different inputs of its own random function.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function HashQuery
variable {Ω α κ : Type} {P : Params} {u S width w : ℕ}

/-- How a run reads its random choices from its own function, and what that costs. -/
structure Sources (P : Params) (u S width w : ℕ) where
  split : Fin u ⊕ Fin P.m ≃ Fin 1088
  hash : RunFunction → P.Hash
  final : RunFunction → P.Hash
  pads : RunFunction → Pads P u
  keys : RunFunction → Fin S → Bits (Fin P.keyLength)
  Θ : RunFunction → Fin width → Bits (Fin w)
  independent : ∀ φ : _ → _ → _ → _ → _ → ℝ,
    (unif RunFunction).ex (fun F => φ (Θ F) (hash F) (pads F) (final F) (keys F)) =
      (unif _).ex fun Θ => (unif _).ex fun hash => (unif _).ex fun pads => (unif _).ex fun final =>
        (unif _).ex fun keys => φ Θ hash pads final keys
  replies {Ω : Type} (R : Ω → RandomFunction) {K} {label : Ω → Label} : HasConstants K → bitsOf label ⊆ K →
    ∀ seed (xs : Fin S → P.Point) focus,
      Replies R K 506000 2250 420000 fun ω (z : Bits (P.HashInput ⊕ Entry)) =>
        answer split seed xs focus (hash (runFunction (R ω) (label ω))) (final (runFunction (R ω) (label ω)))
          (pads (runFunction (R ω) (label ω))) (z ∘ inl) (z ∘ inr)
  evaluates_final {Ω : Type} (R : Ω → RandomFunction) {K} {label : Ω → Label} : HasConstants K →
    bitsOf label ⊆ K → Evaluates R K (2 ^ 20) fun ω => final (runFunction (R ω) (label ω))
  evaluates_pads {Ω : Type} (R : Ω → RandomFunction) {K} {label : Ω → Label} : HasConstants K →
    bitsOf label ⊆ K → Evaluates R K (2 ^ 20) fun ω => pads (runFunction (R ω) (label ω))
  known_keys {Ω : Type} (R : Ω → RandomFunction) {K} {label : Ω → Label} : HasConstants K →
    bitsOf label ⊆ K → ∀ s, Known R K (2 ^ 20) fun ω => keys (runFunction (R ω) (label ω)) s
  known_Θ {Ω : Type} (R : Ω → RandomFunction) {K} {label : Ω → Label} : HasConstants K →
    bitsOf label ⊆ K → ∀ i, Known R K (2 ^ 20) fun ω => Θ (runFunction (R ω) (label ω)) i

namespace Sources

/-- Some bits of the values of a function at some inputs. -/
def cut (input : α → Bits (Fin 1200)) (bit : κ → Fin 1088) (F : Bits (Fin 1200) → Bits (Fin 1088)) :
    α → Bits κ := fun a k => F (input a) (bit k)

/-- Distinct bits of a random function are uniform and independent. -/
theorem ex_cut [Finite α] [Finite κ] {input : α → Bits (Fin 1200)} {bit : κ → Fin 1088}
    (inputs : Injective input) (bits : Injective bit) (φ : (α → Bits κ) → ℝ) :
    (unif _).ex (fun F => φ (cut input bit F)) = (unif _).ex φ := by
  rw [← ex_unif_equiv (Equiv.curry (Bits (Fin 1200)) (Fin 1088) Bit), ← ex_unif_equiv (Equiv.curry α κ Bit) φ,
    ← law_restrict (Ω := Bit) (inputs.prodMap bits)]
  rfl

theorem ex_five {Z A : Type} [Finite Z] [Finite A] [Nonempty A] (z : Fin 5 ↪ Z) (φ : A → A → A → A → A → ℝ) :
    (unif (Z → A)).ex (fun ρ => φ (ρ (z 0)) (ρ (z 1)) (ρ (z 2)) (ρ (z 3)) (ρ (z 4))) =
      (unif A).ex fun a => (unif A).ex fun b => (unif A).ex fun c => (unif A).ex fun d =>
        (unif A).ex (φ a b c d) := by
  let e : (Fin 5 → A) ≃ A × A × A × A × A :=
    ⟨fun f => (f 0, f 1, f 2, f 3, f 4), fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2],
      fun _ => funext fun i => by fin_cases i <;> rfl, fun _ => rfl⟩
  have tuple := ex_unif_equiv e fun p => φ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  rw [← law_restrict (Ω := A) z.injective] at tuple
  simp only [ex_unif_pair] at tuple
  exact tuple

/-- A run that knows its label reads a value with one query. -/
theorem known_cut {R : Ω → RandomFunction} {K} {label : Ω → Label} (known : bitsOf label ⊆ K)
    (name : Bits (Fin 4)) {input : α → Bits (Fin 1200)} (bit : κ → Fin 1088) {a : Ω → α}
    (h : Known R K 4096 fun ω => input (a ω)) : Known R K (2 ^ 20) fun ω =>
      cut input bit (part (a := 4) (b := 1200) (runFunction (R ω) (label ω)) name) (a ω) :=
  ((((Known.given known).append (((Known.const name).append h).comp finSumFinEquiv.symm)).comp
    finSumFinEquiv.symm).query.comp bit).le (by omega)

protected theorem «exists» (sizes : Sizes P) (message : 144 ≤ P.m)
    (few : S ≤ 2 ^ 20 ∧ width ≤ 2 ^ 20 ∧ w ≤ 1088 ∧ P.keyLength ≤ 1088)
    (split : Fin u ⊕ Fin P.m ≃ Fin 1088) : ∃ s : Sources P u S width w, s.split = split := by
  have total : u + P.m = 1088 := by simpa using Fintype.card_congr split
  have short := sizes.2.1
  obtain ⟨e⟩ : Nonempty (P.HashInput ↪ Fin 1200) := Embedding.nonempty_of_card_le (by count_positions)
  obtain ⟨e'⟩ : Nonempty (Fin 256 ⊕ Fin u ↪ Fin 1200) := Embedding.nonempty_of_card_le (by count_positions)
  have numbers {n b : ℕ} (c : ℕ) (few : n ≤ 2 ^ c) (long : c ≤ b) : Nonempty (Fin n ↪ Bits (Fin b)) :=
    Embedding.nonempty_of_card_le (by
      rw [Fintype.card_pi_const, ZMod.card, Fintype.card_fin]
      exact few.trans (Nat.pow_le_pow_right Nat.two_pos long))
  obtain ⟨name⟩ : Nonempty (Fin 5 ↪ Bits (Fin 4)) := numbers 4 (by decide) le_rfl
  obtain ⟨key⟩ : Nonempty (Fin S ↪ Bits (Fin 1200)) := numbers 20 few.1 (by decide)
  obtain ⟨row⟩ : Nonempty (Fin width ↪ Bits (Fin 1200)) := numbers 20 few.2.1 (by decide)
  let own (F : RunFunction) (i : Fin 5) := part (a := 4) (b := 1200) F (name i)
  let Θ := cut row (Fin.castLE few.2.2.1)
  let hash := cut (fun q : Bits P.HashInput => extend e q 0) id
  let pads := cut (fun x : Bits (Fin 256 ⊕ Fin u) => extend e' x 0) (split ∘ inr)
  let keys := cut key (Fin.castLE few.2.2.2)
  refine ⟨{
    split, Θ F := Θ (own F 0), hash F := hash (own F 1), pads F := pads (own F 2)
    final F := hash (own F 3), keys F := keys (own F 4), independent φ := ?_
    replies _ _ _ constants known seed xs focus :=
      replies_answer split seed xs focus sizes constants known (name 1) (name 3) (name 2) e e'
    evaluates_final _ _ _ _ known _ sub _ hx :=
      known_cut (fun _ h => sub (known h)) _ _ (evaluates_pad e sub hx)
    evaluates_pads _ _ _ _ known _ sub _ hx :=
      known_cut (fun _ h => sub (known h)) _ _ (evaluates_pad e' sub hx)
    known_keys _ _ _ _ known s := known_cut known _ _ ((Known.const (key s)).le (by omega))
    known_Θ _ _ _ _ known i := known_cut known _ _ ((Known.const (row i)).le (by omega)) }, rfl⟩
  have uniform := ex_cut (extend_injective e.injective 0) injective_id
  refine Eq.trans ((ex_part (a := 4) (b := 1200) _).trans
    (ex_five name fun a b c d f => φ (Θ a) (hash b) (pads c) (hash d) (keys f)) :) ?_
  refine Eq.trans (Law.ex_congr _ fun _ => ?_) (ex_cut row.injective (Fin.castLE_injective few.2.2.1) _)
  refine Eq.trans (Law.ex_congr _ fun _ => ?_) (uniform _)
  refine Eq.trans (Law.ex_congr _ fun _ => ?_)
    (ex_cut (extend_injective e'.injective 0) (split.injective.comp inr_injective) _)
  refine Eq.trans (Law.ex_congr _ fun _ => ?_) (uniform _)
  exact ex_cut key.injective (Fin.castLE_injective few.2.2.2) _

end Sources
end ShannonKEM.KEM.Simulation
