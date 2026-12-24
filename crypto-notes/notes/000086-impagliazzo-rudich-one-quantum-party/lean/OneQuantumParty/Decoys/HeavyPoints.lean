import OneQuantumParty.Decoys.NewPicture

/-!
# Eve's learner (Lemma 10.3)

Eve reads every point whose weight in the new picture is above `q`. Each such query finds one of Bob's points with
probability above `q`, and so it pays for itself.
-/

noncomputable section
namespace OneQuantumParty.Decoys
open Finset Shared.Quantum
variable {X Y B Q α : Type} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Q] (ξ : Picture X Y B Q)

/-- Conditioning on more of the history does not change Bob's law on average. -/
theorem ex_mass_mul_ex_after {μ : Law α} {later : α → History X Y B} {h : History X Y B}
    (martingale : ∀ v G, (μ.ex fun a => (later a).joint ξ.views v G) = h.joint ξ.views v G) (φ : View X Y B → ℝ) :
    (μ.ex fun a => mass (after ξ (later a)).alice * (after ξ (later a)).views.ex φ) =
      mass (after ξ h).alice * (after ξ h).views.ex φ := by
  simp only [mass_mul_ex_after]
  rw [Law.ex_comm]
  simp only [Law.ex_mul_const, ex_weighted, martingale]

variable [DecidableEq X] (S : View X Y B → Finset X) (q : ℝ) (T : ℕ)

theorem cost_eq :
    ξ.cost q S = mass ξ.alice * ξ.views.ex fun v => ξ.spent + (∑ x ∈ ξ.unread, if x ∈ S v then 1 else 0) / q := by
  simp only [Picture.cost, Picture.weight, Law.ex_add, Law.ex_const, Law.ex_div_const, Law.ex_sum, ← Law.pr_eq]
  exact mul_comm ..

/-- The learner of step 4 reads the heavy points for as long as Eve's budget lasts. -/
def heavyPoints : Learner Y B ξ.unread (T - ξ.spent) where
  Wants h x := x ∈ (after ξ h).unread ∧ q < (after ξ h).weight S x ∧ (domain h.answers).card < T - ξ.spent
  allowed wants := ((mem_unread_after ..).1 wants.1).2
  new wants := ((mem_unread_after ..).1 wants.1).1
  affordable wants := wants.2.2

variable {ξ S q T} {h : History X Y B} {x : X}

/-- Reading a heavy point does not raise the expected cost. -/
theorem ex_cost_read (hq : 0 < q) (unread : x ∈ (after ξ h).unread) (heavy : q < (after ξ h).weight S x) :
    ((unif Y).ex fun y => (after ξ (h.read x y)).cost q S) ≤ (after ξ h).cost q S := by
  have record (y : Y) : domain (after ξ (h.read x y)).record = insert x (domain (after ξ h).record) := by
    rw [domain_after, domain_after, History.read, domain_update, insert_union]
  have spent (y : Y) : (after ξ (h.read x y)).spent = (after ξ h).spent + 1 := by
    rw [Picture.spent, record]
    exact card_insert_of_notMem (mem_compl.1 unread)
  have rest (y : Y) : (after ξ (h.read x y)).unread = (after ξ h).unread.erase x := by
    simp only [Picture.unread, record, compl_insert]
  simp only [cost_eq, spent, rest]
  rw [ex_mass_mul_ex_after ξ (History.ex_joint_read _ ((mem_unread_after ..).1 unread).1)]
  refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg _)
  simp only [← add_sum_erase _ _ unread, add_div, Law.ex_add, Law.ex_const, Law.ex_div_const, ← Law.pr_eq,
    Nat.cast_succ]
  have found : 1 ≤ (after ξ h).views.pr (x ∈ S ·) / q := (one_le_div hq).2 heavy.le
  linarith

/-- Wherever this learner stops, the weights are down to `q`. -/
theorem lightens {k J : ℕ} {final : Law (History X Y B)} (valid : ξ.Valid k T) (hq : 0 < q)
    (reaches : (heavyPoints ξ S q T).Reaches ξ.views (.start J) final) :
    ξ.Lightens (final.map (after ξ)) k T q S q where
  valid ξ' mem := by
    obtain ⟨h, possible, rfl⟩ := Law.mem_support_map.1 mem
    exact valid_after valid (reaches.finished (History.within_start J) h possible).1
  light ξ' mem left x unread := by
    obtain ⟨h, possible, rfl⟩ := Law.mem_support_map.1 mem
    obtain ⟨within, content⟩ := reaches.finished (History.within_start J) h possible
    rw [spent_after within] at left
    exact not_lt.1 fun heavy => content x ⟨unread, heavy, by omega⟩
  mass_eq := by
    have (G : X → Y) : (final.ex fun h => h.likelihood ξ.views G) = 1 :=
      (Law.ex_comm _ ξ.views _).trans (by simp [reaches.ex_joint])
    simp only [Law.ex_map, mass_after, ex_weighted, this]
    simp only [weighted, one_mul, mass]
  cost_le := by
    refine (reaches.ex_le (φ := fun h => (after ξ h).cost q S) (fun h x wants => ex_cost_read hq wants.1 wants.2.1)
      fun h left => ?_).trans_eq ?_
    · simp only [cost_eq]
      exact (ex_mass_mul_ex_after ξ (History.ex_joint_receive _ left) fun v =>
        (after ξ h).spent + (∑ x ∈ (after ξ h).unread, if x ∈ S v then 1 else 0) / q).le
    · simp only [cost_eq, mass_mul_ex_after, History.joint_start, weighted, one_mul, Law.ex_const_mul]
      rfl

end OneQuantumParty.Decoys
