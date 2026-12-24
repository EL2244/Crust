import EKEX.Run.Interpolation

/-! # One round of many runs

Each run prepares something, which may prescribe a body. Then the bodies are interpolated, and each run completes its
round with the body that it gets. If the others leave room, one run can be drawn first, as if it were alone. -/

noncomputable section
namespace EKEX.Run
open Finset Function
variable {p : ℕ} [Modulus p] {V L D : ℕ} {X Y : Type} (prescribes : X → Option (Fin L → ZMod p × ZMod p))

def together (D : ℕ) (prepare : Fin V → Law X) (complete : Fin V → X → (Fin L → ZMod p × ZMod p) → Law Y) :
    Law (Fin V → Y) :=
  (Law.pi prepare).bind fun x => (interpolate D fun i => prescribes (x i)).bind fun body =>
    Law.pi fun i => complete i (x i) (body i)

/-- The round of a run on its own. -/
def singly (prepare : Law X) (complete : X → (Fin L → ZMod p × ZMod p) → Law Y) : Law Y :=
  prepare.bind fun x => (ownBody (prescribes x)).bind (complete x)

variable {prescribes} {prepare prepare' : Fin V → Law X}
  {complete complete' : Fin V → X → (Fin L → ZMod p × ZMod p) → Law Y} {i : Fin V}

/-- The other runs depend on run `i` only through its body. -/
theorem ex_together (hV : V ≤ p * p) {busy : Finset (Fin V)} (room : #busy < D)
    (idle : ∀ j, j ≠ i → ∀ x ∈ (prepare j).support, (prescribes x).isSome → j ∈ busy)
    (same : ∀ j, j ≠ i → prepare' j = prepare j ∧ complete' j = complete j) (φ : (Fin V → Y) → ℝ) (y₀ : Y) :
    (together prescribes D prepare' complete').ex φ =
      (prepare' i).ex fun x => (ownBody (prescribes x)).ex fun β => (complete' i x β).ex fun y =>
        (Law.pi prepare).ex fun c => (interpolate D (update (fun j => prescribes (c j)) i (some β))).ex fun body =>
          (Law.pi fun j => if j = i then .pure y₀ else complete j (c j) (body j)).ex fun ys => φ (update ys i y) := by
  rw [together, Law.ex_bind, ex_pi_off i fun j h => (same j h).1]
  refine Law.ex_congr _ fun x => ?_
  simp only [Law.ex_comm (complete' i x _) (Law.pi prepare)]
  rw [Law.ex_comm (ownBody _)]
  refine Law.ex_congr_support _ fun c hc => ?_
  have few : #{j | j ≠ i ∧ (prescribes (update c i x j)).isSome} < D := by
    refine (card_le_card fun j hj => ?_).trans_lt room
    obtain ⟨ne, h⟩ := (mem_filter.1 hj).2
    exact idle j ne _ (Law.mem_support_pi.1 hc j) (by rwa [update_of_ne ne] at h)
  have last (body : Fin V → Fin L → ZMod p × ZMod p) :=
    ex_pi_off (μ := fun j => if j = i then .pure y₀ else complete j (c j) (body j))
      (ν := fun j => complete' j (update c i x j) (body j)) i (fun j h => by simp [h, (same j h).2]) φ
  simp only [Law.ex_bind, last, update_self]
  refine (ex_interpolate hV _ i few fun β body => (complete' i x β).ex fun y =>
    (Law.pi fun j => if j = i then .pure y₀ else complete j (c j) (body j)).ex fun ys => φ (update ys i y)).trans ?_
  rw [update_self]
  refine Law.ex_congr _ fun β => ?_
  rw [Law.ex_comm, show update (fun j => prescribes (update c i x j)) i (some β) =
    update (fun j => prescribes (c j)) i (some β) by ext1 j; by_cases h : j = i <;> simp [h]]

/-- Run `i` may be drawn on its own, and then be replaced by any run that prescribes the same body. -/
theorem together_isolate (hV : V ≤ p * p) {busy : Finset (Fin V)} (room : #busy < D)
    (idle : ∀ j, j ≠ i → ∀ x ∈ (prepare j).support, (prescribes x).isSome → j ∈ busy)
    {prepare' : Y → Fin V → Law X} {complete' : Y → Fin V → X → (Fin L → ZMod p × ZMod p) → Law Y}
    (same : ∀ y j, j ≠ i → prepare' y j = prepare j ∧ complete' y j = complete j)
    (fixed : ∀ x, ∀ β ∈ (ownBody (prescribes x)).support, ∀ y ∈ (complete i x β).support,
      ∃ x', prepare' y i = .pure x' ∧ prescribes x' = some β) :
    together prescribes D prepare complete = (singly prescribes (prepare i) (complete i)).bind fun y =>
      (together prescribes D (prepare' y) (complete' y)).map (update · i y) := by
  obtain ⟨y₀⟩ := (singly prescribes (prepare i) (complete i)).nonempty
  refine Law.ext' fun φ => ?_
  rw [ex_together hV room idle (fun _ _ => ⟨rfl, rfl⟩) φ y₀]
  simp only [singly, Law.ex_bind, Law.ex_map]
  refine Law.ex_congr _ fun x => Law.ex_congr_support _ fun β hβ => Law.ex_congr_support _ fun y hy => ?_
  obtain ⟨x', pure, body⟩ := fixed x β hβ y hy
  rw [ex_together hV room idle (same y) _ y₀]
  simp only [pure, Law.ex_pure, body, ownBody, update_idem, Law.ex_const]

end EKEX.Run
