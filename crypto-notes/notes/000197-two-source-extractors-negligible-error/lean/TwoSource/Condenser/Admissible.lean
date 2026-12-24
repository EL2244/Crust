import TwoSource.Condenser.Circuit
import TwoSource.Condenser.Voters

/-!
# The circuit meets the hypotheses of Theorem 8.2 (Lemma 11.5)

The grandchildren of a gate of even height form a `W × W` grid. The exceptional ones lie in a few rows, and also in a
few columns. So the gate and each of its children keep almost all their children.
-/

noncomputable section

namespace TwoSource.Elections.Guarantees

variable {Ω ι α Label Seed Advice β : Type} [Fintype Seed] [Nonempty Seed] [Fintype Advice] [Fintype β] [Nonempty β]
  {E : Elections α Label Seed Advice β} {m u L : ℕ} (G : E.Guarantees m u L)

/-- What can go wrong at the grandchild `(a, b)` of a gate of height `2 j + 2` with the label `f`: two bad seeds, a bad
symbol, or a collision. -/
def Spoiled (B₀ : Seed → Prop) (Y : Finset Label) (j pos : ℕ) (f : Label) (a b : ℕ) : Prop :=
  (j = 0 ∧ B₀ (E.sample f a) ∧ B₀ (E.sample f b)) ∨
    G.BadLabel B₀ j (E.symbol j f (a * E.W + b)) ∨ E.Collision Y j pos f (a * E.W + b)

variable {G} {B₀ : Seed → Prop} {μ : Law Ω} {X : ι → Ω → α} {Y : Finset Label} {j b : ℕ} {v : Node ι Label} {f : Label}

/-- Nothing else makes a node exceptional. -/
theorem spoiled_of_exceptional (hj : j < E.h) (hv : E.Occurs m Y (2 * j + 1) v) (hb : b < E.W)
    (exceptional : (G.circuit B₀ X Y).Exceptional (2 * j) (E.child (2 * j) v b)) :
    G.Spoiled B₀ Y j (v.pos / E.W) v.label (v.pos % E.W) b := by
  replace exceptional := exceptional.imp_left fun bad => not_not.1 (not_and.1 bad (hv.child hb))
  rcases j with _ | j
  · have bad : G.BadInput B₀ Y 0 (E.child 0 v b) :=
      exceptional.resolve_right (not_isShared hb fun _ _ => childLabel_zero)
    simp only [BadInput, child, childLabel_zero, seedOf, child_div hb, Nat.mul_add_mod_of_lt hb, child_mod_sq hb] at bad
    exact bad.imp (fun seeds => ⟨rfl, seeds false, seeds true⟩) Or.inr
  · have symbol (f : Label) : E.childLabel (2 * (j + 1)) (v.pos * E.W + b) f =
        E.symbol (j + 1) f (v.pos % E.W * E.W + b) := by rw [childLabel_even j.succ_pos hj, child_mod_sq hb]
    refine Or.inr (exceptional.imp (fun bad => ?_) fun shared => ?_)
    · exact symbol _ ▸ (badInput_even (j := j) (by omega)).1 bad
    · obtain ⟨y, hy, collision⟩ := of_isShared hb shared
      exact ⟨y, hy, by rwa [symbol, symbol, label_odd] at collision⟩

/-- By the distance of the code, each of the other inputs causes few collisions. -/
theorem few_collisions (few : Y.card ≤ u) (valid : ∀ y ∈ Y, y ∈ G.labels E.h) (hj : j < E.h)
    (hf : f ∈ G.labels (j + 1)) (pos : ℕ) : AtMost (u * G.e) fun c => c < E.W * E.W ∧ E.Collision Y j pos f c := by
  have others : AtMost u fun y => y ∈ Y ∧ E.label y (2 * j + 2) pos ≠ f := (atMost_mem few).subset fun _ => And.left
  exact (others.bind fun y hy => G.distance j hj _ (G.label_mem (valid y hy.1) hj pos) f hf hy.2).subset
    fun c ⟨hc, y, hy, ne, same⟩ => ⟨y, ⟨hy, ne⟩, hc, same⟩

/-- Below a label that is not bad, everything that goes wrong lies in a small square `A × A`. -/
theorem spoiled_confined (few : Y.card ≤ u) (valid : ∀ y ∈ Y, y ∈ G.labels E.h) (hj : j < E.h)
    (hf : f ∈ G.labels (j + 1)) (good : ¬G.BadLabel B₀ (j + 1) f) (pos : ℕ) :
    ∃ A : Finset ℕ, G.t * A.card ≤ E.W ∧ ∀ a < E.W, ∀ b < E.W, G.Spoiled B₀ Y j pos f a b → a ∈ A ∧ b ∈ A := by
  have seeds : AtMost G.e fun a => a < E.W ∧ j = 0 ∧ B₀ (E.sample f a) := by
    rcases j with _ | j
    exacts [(not_not.1 (not_and.1 good hf)).subset fun a h => ⟨h.1, h.2.2⟩, atMost_of_forall_not (by simp)]
  have symbols : AtMost G.e fun c => c < E.W * E.W ∧ G.BadLabel B₀ j (E.symbol j f c) := by
    rcases j with _ | j
    exacts [atMost_of_forall_not fun _ => And.right, not_not.1 (not_and.1 good hf)]
  have cells := (symbols.or (few_collisions few valid hj hf pos)).subset fun c => and_or_left.1
  obtain ⟨A, card, mem⟩ := (seeds.or ((cells.image (· / E.W)).or (cells.image (· % E.W)))).exists_finset
  refine ⟨A, (Nat.mul_le_mul_left _ (card.trans_eq (by ring))).trans G.e_le, ?_⟩
  rintro a ha b hb (⟨bottom, left, right⟩ | cell)
  · exact ⟨(mem a).1 (.inl ⟨ha, bottom, left⟩), (mem b).1 (.inl ⟨hb, bottom, right⟩)⟩
  · exact ⟨(mem a).1 (.inr (.inl ⟨_, ⟨child_lt ha hb, cell⟩, child_div hb⟩)),
      (mem b).1 (.inr (.inr ⟨_, ⟨child_lt ha hb, cell⟩, Nat.mul_add_mod_of_lt hb⟩))⟩

/-- (Few exceptional nodes.) A gate of odd height loses the columns in `A`, and a gate of even height the rows. -/
theorem few_exceptional (few : Y.card ≤ u) (valid : ∀ y ∈ Y, y ∈ G.labels E.h) {i : ℕ} (hi : i < 2 * E.h)
    (hv : v ∈ (G.circuit B₀ X Y).good (i + 1)) :
    ∃ A : Finset ℕ, G.t * A.card ≤ E.W ∧ ∀ a < E.W, a ∉ A → (G.circuit B₀ X Y).Clean i (E.child i v a) := by
  obtain ⟨y, hy, label⟩ := hv.1.2
  obtain ⟨j, hj, rfl | rfl⟩ : ∃ j < E.h, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega, by omega⟩
  · have hf : v.label ∈ G.labels (j + 1) := (label.trans label_odd).symm ▸ G.label_mem (valid y hy) hj _
    obtain ⟨A, small, confined⟩ := spoiled_confined few valid hj hf (mt (badInput_odd hj).2 hv.2) (v.pos / E.W)
    refine ⟨A, small, fun b hb outside => ?_⟩
    have ordinary : ¬(G.circuit B₀ X Y).Exceptional (2 * j) (E.child (2 * j) v b) := fun exceptional =>
      outside (confined _ (Nat.mod_lt _ G.W_pos) b hb (spoiled_of_exceptional hj hv.1 hb exceptional)).2
    rcases j with _ | j
    · exact ⟨ordinary, trivial⟩
    · exact ⟨ordinary, intact_even (j := j) (by omega) (not_not.1 (not_or.1 ordinary).1)⟩
  · have hf : v.label ∈ G.labels (j + 1) := label.symm ▸ G.label_mem (valid y hy) hj _
    obtain ⟨A, small, confined⟩ := spoiled_confined few valid hj hf (mt (badInput_even hj).2 hv.2) v.pos
    refine ⟨A, small, fun a ha outside => ⟨not_exceptional_odd hj hv ha, fun c hc exceptional => ?_⟩⟩
    obtain ⟨b, hb, rfl⟩ := mem_children.1 hc
    replace hb := hb.trans_le (G.arity_le _)
    have spoiled := spoiled_of_exceptional hj (hv.1.child ha) hb exceptional
    simp only [child, childLabel_odd, child_div ha, Nat.mul_add_mod_of_lt ha] at spoiled
    exact outside (confined a ha b hb spoiled).1

/-- No advice is used twice by good voters on the same source. -/
theorem advice_fresh {w : Node ι Label} (hv : v ∈ (G.circuit B₀ X Y).good 0) (hw : w ∈ (G.circuit B₀ X Y).good 0)
    (c c' : Bool) (source : v.source = w.source) (same : E.adviceOf v.pos v.label c = E.adviceOf w.pos w.label c') :
    v = w ∧ c = c' := by
  have v_lt := hv.1.pos_lt G.W_pos
  have w_lt := hw.1.pos_lt G.W_pos
  obtain ⟨number, symbol⟩ := G.advice_injective _ (by split_ifs <;> omega) _ (by split_ifs <;> omega)
    _ (G.symbol_mem _ _ _) _ (G.symbol_mem _ _ _) same
  obtain ⟨pos, rfl⟩ : v.pos = w.pos ∧ c = c' := by cases c <;> cases c' <;> simp at number ⊢ <;> omega
  obtain ⟨y, hy, label⟩ := hw.1.2
  rw [label_zero, ← pos] at label
  rw [← pos] at symbol
  exact ⟨Node.ext source pos (by_contra fun ne => hv.2 (.inr ⟨y, hy, label ▸ ⟨Ne.symm ne, symbol.symm⟩⟩)), rfl⟩

/-- **Lemma 11.5.** -/
theorem admissible (few : Y.card ≤ u) (valid : ∀ y ∈ Y, y ∈ G.labels E.h) :
    (G.circuit (G.BadSeed μ X) X Y).Admissible μ G.parameters where
  card_output i hi v _ := card_children.trans (ite_eq_left (Nat.succ_injective hi))
  card_gate i hi v _ := card_children.trans (ite_eq_right (Nat.lt_of_succ_lt_succ hi).ne)
  few_exceptional i hi v hv := by
    classical
    obtain ⟨A, small, clean⟩ := few_exceptional few valid (Nat.lt_of_succ_lt_succ hi) hv
    refine ⟨A.image (E.child i v), (Nat.mul_le_mul_left _ Finset.card_image_le).trans small, fun c hc outside => ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_children.1 hc
    exact clean a (ha.trans_le (G.arity_le i)) (mt (Finset.mem_image_of_mem _) outside)
  independent U good card := by
    have one_good_seed (v) (hv : v ∈ U) :
        ∃ c, GoodSeed E.extract μ X v.source (2 * G.t) G.ε (E.seedOf v.pos v.label c) :=
      by_contra fun none => (good v hv).2 (.inl fun c => ⟨v.source, not_exists.1 none c⟩)
    refine (voters_almost_independent Node.source (fun v => E.seedOf v.pos v.label) (fun v => E.adviceOf v.pos v.label)
      U card (fun v hv w hw => advice_fresh (good v hv) (good w hw)) one_good_seed).trans (le_trans ?_ G.ε_le)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 card) G.ε_nonneg

end TwoSource.Elections.Guarantees
