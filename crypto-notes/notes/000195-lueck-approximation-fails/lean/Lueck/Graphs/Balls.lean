import Lueck.Definitions.Graphs
import Shared.Algebra.Graphs.Walks

/-!
# Balls in a graph and in its covers
-/

noncomputable section

open SimpleGraph

namespace Lueck

variable {U V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W} {B : SimpleGraph U} {r : ℕ} {v : V} {w : W} {u : U}

theorem mem_ball_succ {v' : V} : v' ∈ G.ball v (r + 1) ↔ ∃ p : G.Walk v v', p.length ≤ r := by
  rw [mem_ball, ENat.lt_add_one_iff (ENat.natCast_ne_top r), SimpleGraph.edist_comm, edist_le_iff]

theorem SameBall.symm : SameBall r G v G' w → SameBall r G' w G v :=
  fun ⟨e, h⟩ => ⟨e.symm, by rw [← h, e.symm_apply_apply]⟩

theorem SameBall.trans : SameBall r G v G' w → SameBall r G' w B u → SameBall r G v B u :=
  fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e.trans e', (congrArg e' h).trans h'⟩

theorem SameWeightedBall.symm {a : V → V → ℤ} {b : W → W → ℤ} :
    SameWeightedBall r G a v G' b w → SameWeightedBall r G' b w G a v :=
  fun ⟨e, h, same⟩ => ⟨e.symm, by rw [← h, e.symm_apply_apply], fun x y adj => by
    simpa using (same (e.symm x) (e.symm y) (e.symm.map_adj_iff.2 adj)).symm⟩

theorem SameWeightedBall.trans {a : V → V → ℤ} {b : W → W → ℤ} {c : U → U → ℤ} :
    SameWeightedBall r G a v G' b w → SameWeightedBall r G' b w B c u → SameWeightedBall r G a v B c u :=
  fun ⟨e, h, same⟩ ⟨e', h', same'⟩ => ⟨e.trans e', (congrArg e' h).trans h', fun x y adj =>
    (same' (e x) (e y) (e.map_adj_iff.2 adj)).trans (same x y adj)⟩

theorem finite_ball (h : ∀ v, {v' | G.Adj v v'}.Finite) (r : ℕ) (v : V) : (G.ball v (r + 1)).Finite := by
  induction r generalizing v with
  | zero => exact (Set.finite_singleton v).subset fun _ hv =>
      let ⟨_, hp⟩ := mem_ball_succ.1 hv; (Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)).symm
  | succ r ih =>
    refine (((h v).biUnion fun v' _ => ih v').insert v).subset fun x hx => ?_
    obtain ⟨_ | ⟨adj, p⟩, hp⟩ := mem_ball_succ.1 hx
    · exact .inl rfl
    · exact .inr (Set.mem_biUnion adj (mem_ball_succ.2 ⟨p, Nat.le_of_succ_le_succ hp⟩))

/-- A covering map is an isomorphism on every ball in which it merges no vertices and creates no edges. -/
theorem exists_iso_of_covering (f : V → W) (centre : f v = w) (map : ∀ a b, G.Adj a b → G'.Adj (f a) (f b))
    (lift : ∀ a b', G'.Adj (f a) b' → ∃ b, G.Adj a b ∧ f b = b') (injective : Set.InjOn f (G.ball v (r + 1)))
    (reflect : ∀ a ∈ G.ball v (r + 1), ∀ b ∈ G.ball v (r + 1), G'.Adj (f a) (f b) → G.Adj a b) :
    ∃ e : G.induce (G.ball v (r + 1)) ≃g G'.induce (G'.ball w (r + 1)), ∀ a, (e a).val = f a := by
  subst centre
  have lift_walk {a' b' : W} (p' : G'.Walk a' b') :
      ∀ a, f a = a' → ∃ (b : V) (p : G.Walk a b), f b = b' ∧ p.length = p'.length := by
    induction p' with
    | nil => exact fun a e => ⟨a, .nil, e, rfl⟩
    | cons h _ ih =>
      rintro a rfl
      obtain ⟨c, adj, e⟩ := lift _ _ h
      obtain ⟨b, p, e, length⟩ := ih c e
      exact ⟨b, .cons adj p, e, congrArg (· + 1) length⟩
  have into (a : G.ball v (r + 1)) : f a ∈ G'.ball (f v) (r + 1) :=
    let ⟨p, hp⟩ := mem_ball_succ.1 a.2
    mem_ball_succ.2 ⟨p.map ⟨f, map _ _⟩, (p.length_map _).trans_le hp⟩
  refine ⟨⟨.ofBijective (fun a => ⟨f a, into a⟩)
    ⟨fun a b e => Subtype.ext (injective a.2 b.2 (congrArg Subtype.val e)), fun b' => ?_⟩,
    fun {a b} => ⟨reflect a a.2 b b.2, map a b⟩⟩, fun _ => rfl⟩
  obtain ⟨p', hp'⟩ := mem_ball_succ.1 b'.2
  obtain ⟨b, p, e, length⟩ := lift_walk p' v rfl
  exact ⟨⟨b, mem_ball_succ.2 ⟨p, length.trans_le hp'⟩⟩, Subtype.ext e⟩

end Lueck
