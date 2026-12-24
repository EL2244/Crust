import Vrf.Hash.Clock.Statement.Many
import Vrf.Hash.Clock.Witness.Pins
/-! The pins of the game for many owners, and the inputs of ref.py under several salts. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum

theorem two_coins (E : Bool → Bool → Prop) : Env.closed.Pr (sample (unif Bool) >>= fun a => sample (unif Bool) >>= fun b =>
    (pure (E a b) : Prog Empty (fun _ => Unit) Prop)) = (∑ a, ∑ b, if E a b then 1 else 0) / 4 := by
  rw [Env.Pr, Env.law_sample_seq]
  simp only [Env.law_sample_seq, Env.law_pure, PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.sum_bool,
    Fintype.card_bool, eq_iff_iff, true_iff]
  by_cases a : E true true <;> by_cases b : E true false <;> by_cases c : E false true <;> by_cases d : E false false <;>
    simp [a, b, c, d, ENNReal.toReal_add, ENNReal.mul_eq_top] <;> norm_num
theorem every_pure {n : ℕ} {α : Fin n → Type} (a : ∀ i, α i) :
    every (M := Prog Empty fun _ => Unit) n (fun i => pure (a i)) = pure a := by
  induction n with
  | zero => exact congrArg pure (funext fun i => i.elim0)
  | succ n ih => rw [every, ih, pure_bind, pure_bind]; exact congrArg pure (Fin.cons_self_tail a)
theorem manyPins : ManyPins := by
  have c : ∀ i, Crowd.forges (fun _ : Fin 2 => badge) Env.closed (fun p => .ret ⟨1, 0, true, p i⟩) = Env.closed.Pr
      (sample (unif Bool) >>= fun a => sample (unif Bool) >>= fun b => pure ((![a, b] i == b) = true ∧ 0 < 1 ∧
        (0, true) ∉ ([] : List (ℕ × Bool)) ∧ (False → 0 < 0))) := fun i => by fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_, by rw [c, two_coins]; simp; norm_num, by rw [c, two_coins]; simp; norm_num⟩ <;>
    simp only [duel, Crowd.forges, Code.run, Crowd.game, Evolving.game, map_pure, every_pure, List.foldr, Prog.serve, Evolving.answer,
      Evolving.Wins, ← Prog.bind_eq, ← Prog.pure_eq] <;> simp [pr_pure]
theorem keyed_inj {s : Shape} {a b L : ℕ} (ρ : Half) : Function.Injective (Point.keyed (s := s) (a := a) (b := b) (L := L) ρ) := by
  rintro (_|_|_|_|_|_|⟨_, _, _, ⟨⟨x, y⟩, m⟩, _⟩|_|_) (_|_|_|_|_|_|⟨_, _, _, ⟨⟨x', y'⟩, m'⟩, _⟩|_|_) <;>
    simp +contextual [Point.keyed, Subtype.ext_iff]
  intro _ _ _ e _ _
  exact ⟨funext fun i => by simpa using congrFun e (.castAdd b (.castAdd 16 i)), funext fun i => by simpa using congrFun e (.natAdd _ i)⟩
theorem manyMeets : ManyMeets := fun s n a b L ρ h => by
  have i : ∀ ρ (p q : Point s ((Str a × Str b) × Short L)), (p.keyed ρ).bytes ρ = (q.keyed ρ).bytes ρ → p = q :=
    fun ρ p q e => by
      refine keyed_inj ρ ((encodes s _ ρ).1 ?_ ?_ e) <;> [generalize p = r; generalize q = r] <;>
        rcases r with _|_|_|_|_|_|⟨_, _, _, m, _⟩|_|_ <;> first | trivial | exact lt_of_le_of_lt (Nat.add_le_add_right m.2.2 4) h
  have bare : ∀ ρ ρ' (p : Point s ((Str a × Str b) × Short L)), p.Bare → (p.keyed ρ).bytes ρ = (p.keyed ρ').bytes ρ' := by
    rintro _ _ (_|_|_|_|_|_|_|_|_) c <;> first | rfl | cases c
  refine ⟨fun u => ⟨_, i (ρ u)⟩, fun _ _ => rfl,
      ⟨fun k u u' e => ?_, fun k u u' p p' (e : (p.keyed _).bytes _ = (p'.keyed _).bytes _) => ?_⟩,
    fun u => Prog.Calls.call_zero (R := fun _ => Node) (decide_eq_false ?_) 0⟩
  · exact (k u u' (.node 0 0 0) (.node 0 0 0)
        (congrArg (fun r => (Point.keyed (a := a) (b := b) (L := L) r (.node 0 0 0)).bytes r) e)).2.resolve_right id
  · by_cases c : p.Bare
    · exact ⟨i _ _ _ ((bare _ _ p c).symm.trans e), .inr c⟩
    by_cases c' : p'.Bare
    · exact absurd (i _ _ _ (e.trans (bare _ _ p' c')) ▸ c') c
    obtain rfl : u = u' := k (by
      rcases p with _|_|_|_|_|_|_|_|_ <;> (try exact absurd trivial c) <;> rcases p' with _|_|_|_|_|_|_|_|_ <;>
          (try exact absurd trivial c') <;>
        simp only [Point.keyed, Point.bytes, List.cons_append, List.append_assoc, List.cons.injEq, app_str] at e <;>
        first | exact absurd e.1 (by decide) | exact e.2.1 | exact funext fun i => by simpa using congrFun e.2.1 (.castAdd b (.natAdd a i)))
    exact ⟨i _ _ _ e, .inl rfl⟩
  · rintro ⟨_|_|_|_|_|_|_|_|_, e⟩ <;> cases e
theorem manyLives : ManyLives := fun _ _ _ ⟨x⟩ S ⟨f⟩ =>
  ⟨⟨fun _ => .ask (.inl x) fun _ => .ret f, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ h => by cases h.1⟩,
    ⟨{ X := Unit, V := Unit, W := Unit, K := 1 }, fun _ => 1, fun _ => .layer {0} (fun _ => .ask (.inl x) fun _ => .ret ()) (.ret f)⟩,
    ⟨by simp [mass], fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩, fun _ h => by cases h.2.1⟩
end Vrf.Hash.Clock
