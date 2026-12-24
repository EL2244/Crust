import ShortCollisions.MerkleDamgard.TwoWalks

/-!
# How new edges can widen a funnel

A funnel is a vertex with many ancestors. Add edges to a graph without funnels. Searching backwards from a vertex, one meets two
of the new edges at once only if their heads have a common descendant in the old graph. So unless many pairs *meet* in this way,
the number of ancestors grows by little more than the depth `B` of the search.
-/

noncomputable section
namespace ShortCollisions.MD.Short

variable {V Block : Type} {H : V × Block → V} {G G' old : V × Block → Prop} {B : ℕ} {A A' : ℝ}

/-- Two distinct edges whose heads have a common descendant in `old`. -/
def Meet (H : V × Block → V) (old : V × Block → Prop) (B : ℕ) (e e' : V × Block) : Prop :=
  e ≠ e' ∧ ∃ v, Reaches H old B (H e) v ∧ Reaches H old B (H e') v

theorem Meet.symm {e e' : V × Block} (h : Meet H old B e e') : Meet H old B e' e := ⟨h.1.symm, h.2.imp fun _ h => h.symm⟩

variable [Fintype V]

/-- No vertex has more than `A` ancestors. -/
def FewAncestors (H : V × Block → V) (G : V × Block → Prop) (B : ℕ) (A : ℝ) : Prop := ∀ v, count (Reaches H G B · v) ≤ A

theorem FewAncestors.mono (h : FewAncestors H G' B A') (sub : ∀ x, G x → G' x) (le : A' ≤ A) : FewAncestors H G B A :=
  fun v => ((count_mono fun _ reach => reach.mono sub).trans (h v)).trans le

theorem fewAncestors_of_no_edges (empty : ∀ x, ¬G x) (hA : 1 ≤ A) : FewAncestors H G B A := fun v =>
  ((count_mono fun _ h => (Reaches.eq_or_head h).resolve_right fun ⟨x, hx, _⟩ => empty x hx).trans (count_eq v).le).trans hA

variable [Fintype Block]

/-- If no two new edges meet, the search backwards passes through the new edges one after another. -/
theorem FewAncestors.of_no_meeting (few : FewAncestors H old B A)
    (apart : ∀ e e', G e ∧ ¬old e → G e' ∧ ¬old e' → ¬Meet H old B e e') : FewAncestors H G B ((B + 1) * A) := by
  suffices h : ∀ j ≤ B, ∀ v, count (Reaches H G j · v) ≤ (j + 1) * A from h B le_rfl
  intro j
  induction j with
  | zero =>
    refine fun _ v => le_trans (count_mono fun u h => ?_) (by simpa using few v)
    exact ((h.or_last_outside old).resolve_right fun ⟨_, _, _, _, _, lt, _⟩ => Nat.not_lt_zero _ lt).of_le (Nat.zero_le B)
  | succ j ih =>
    intro le v
    have hA : 0 ≤ A := (count_nonneg _).trans (few v)
    let last (e : V × Block) : Prop := (G e ∧ ¬old e) ∧ Reaches H old B (H e) v
    have unique : count last ≤ 1 := count_le_one fun e e' h h' => not_not.1 fun ne => apart e e' h.1 h'.1 ⟨ne, v, h.2, h'.2⟩
    calc _ ≤ count (Reaches H old B · v) + count fun u => ∃ e, last e ∧ Reaches H G j u e.1 :=
          count_le_add fun u h => (h.or_last_outside old).imp (·.of_le le)
            fun ⟨e, he, new, after, i, lt, before⟩ => ⟨e, ⟨⟨he, new⟩, after.of_le le⟩, before.of_le (by omega)⟩
      _ ≤ A + 1 * ((j + 1) * A) := add_le_add (few v) ((count_le_mul (fun _ h => h) fun e _ => ih (by omega) e.1).trans
          (mul_le_mul_of_nonneg_right unique (by positivity)))
      _ = _ := by push_cast; ring

/-- Each further edge adds the ancestors of one vertex. -/
theorem FewAncestors.add_edges (few : FewAncestors H G' B A) {Y : V × Block → Prop} (sub : ∀ x, G x → G' x ∨ Y x) :
    FewAncestors H G B ((1 + count Y) * A) := fun v =>
  calc _ ≤ count (Reaches H G' B · v) + count fun u => ∃ e, Y e ∧ Reaches H G' B u e.1 :=
        count_le_add fun _ h => (h.or_first_outside G').imp_right
          fun ⟨e, he, new, before⟩ => ⟨e, (sub e he).resolve_left new, before⟩
    _ ≤ A + count Y * A := add_le_add (few v) (count_le_mul (fun _ h => h) fun e _ => few e.1)
    _ = _ := by ring

end ShortCollisions.MD.Short
