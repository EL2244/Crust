import Vrf.Transparency.Main.Bytes
import Vrf.Transparency.Witness.PinsFinder
import Vrf.Transparency.Witness.Trees
/-! # The audit over published keys: pins, honest runs and controls -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Toy Merkle Agreement
namespace Agreement.Published
section
variable {G₀ G U Y Key Pub Pk D N Z P K : Type} {R₀ : G₀ → Type} {R : G → Type} {V : Z → Type}
  (L : Labelling R₀ U Y Key Pub) (T : Tree Pk Y D N) (Γ : System L.rel V P K) (E : Env (G ⊕ Z) (Two R V))
theorem wins_mono {S W α} {rel : S → W → Prop} (Γ : System rel V P K) (B : World R V α) (l) {a b : α → Prop} (h : ∀ o, a o → b o) :
    wins Γ E B l a ≤ wins Γ E B l b := by
  have e (c) : wins Γ E B l c = E.Pr ((fun r => (∀ v ∈ r.2, v = true) ∧ c r.1) <$> (B >>= fun a => (a, ·) <$> Γ.verdicts (l a))) := by
    simp only [wins, ← bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rw [e, e]; exact E.pr_mono_map _ fun _ _ x => ⟨x.1, h _ x.2⟩
theorem twice_ge (pub : Pk → Pub) (B : World R V _) : Twice.forks L pub T Γ E B ≤ twice L T Γ E B :=
  wins_mono E Γ B _ fun _ h => ⟨pub, h⟩
/-- Pin: a win under any fixed hashes is a win, and the finders print only two keys that open one public key or a break of the tree. -/
theorem pin (pub : Pk → Pub) (B : World R V _) (B' : World R V _) :
    Twice.forks L pub T Γ E B ≤ twice L T Γ E B ∧ Run.forks L pub T Γ E B' ≤ run L T Γ E B' ∧
    (∀ p k k', Holds L T (.inl (p, k, k')) ↔ k ≠ k' ∧ L.opens p k ∧ L.opens p k') ∧ (∀ b, Holds L T (.inr b) ↔ T.Holds b) ∧
    Leaves (fun r => ∀ b ∈ r, Holds L T b) (twiceFinder L T Γ B) ∧ Leaves (fun r => ∀ b ∈ r, Holds L T b) (runFinder L T Γ B') :=
  ⟨twice_ge L T Γ E pub B, wins_mono E Γ B' _ fun _ h => ⟨⟨pub, h.1⟩, h.2⟩, fun _ _ _ => .rfl, fun _ => .rfl,
    found .., found ..⟩
/-- A server that gives no proof leaves both finders with nothing, unless the tree's hash breaks at the points of its paths. -/
theorem idle (o : Twice U Y Pub Pk D N P) (o' : Run U Y Pub Pk D N P) (e : o.proofs = []) (e' : o'.proofs = [])
    (nb : ∀ b ∈ suspects (T.points o.a.1 o.a.2) (T.points o.a'.1 o.a'.2), ¬ T.Holds b) (nb' : ∀ b ∈ T.against (o'.pk o'.e)
      (o'.leaves o'.e) o'.a.1 [o'.a.2] ++ T.against (o'.pk o'.e') (o'.leaves o'.e') o'.a'.1 [o'.a'.2], ¬ T.Holds b) :
    E.Pr ((·.isSome) <$> twiceFinder L T Γ (pure o : World R V _)) = 0 ∧ E.Pr ((·.isSome) <$> runFinder L T Γ (pure o' : World R V _)) = 0 := by
  constructor <;> simp [twiceFinder, runFinder, finder, extractor, System.plain, System.ideal, checks, Prog.via, Prog.serve,
    e, e', pairs, Holds] <;> refine pr_zero E fun h => ?_
  · obtain ⟨b, m, h⟩ := h; exact nb b m (of_decide_eq_true h)
  · rcases h with ⟨b, m, h⟩ | ⟨b, m, h⟩
    exacts [nb' b (List.mem_append_left _ m) (of_decide_eq_true h), nb' b (List.mem_append_right _ m) (of_decide_eq_true h)]
/-- Pin: the finders pair only public keys in the statements with extracted keys. -/
theorem pairs_pin (l : List (Says U Y Pub × P)) (w : List (Key × Key)) (b : Pub × Key × Key ⊕ Merkle.Break Pk Y D N) :
    b ∈ pairs l w ↔ ∃ x ∈ l, ∃ p ∈ x.1.pubs, ∃ k ∈ keys w, ∃ k' ∈ keys w, b = .inl (p, k, k') := by
  refine List.mem_map.trans ⟨fun ⟨⟨p, k, k'⟩, m, e⟩ => ?_, fun ⟨x, m, p, q, k, a, k', c, e⟩ =>
    ⟨(p, k, k'), List.pair_mem_product.2 ⟨List.mem_flatMap.2 ⟨x, m, q⟩, List.pair_mem_product.2 ⟨a, c⟩⟩, e.symm⟩⟩
  obtain ⟨m, n⟩ := List.pair_mem_product.1 m
  obtain ⟨x, m, q⟩ := List.mem_flatMap.1 m
  exact ⟨x, m, p, q, k, (List.pair_mem_product.1 n).1, k', (List.pair_mem_product.1 n).2, e.symm⟩
end
/-- On the toy cipher with a constant hash the game on one root is won, and with a free hash neither finder ever prints. -/
theorem small (E) : twice (G := Empty) (R := fun _ => Unit) Small.L (⟨fun _ => (), (), F8.bits⟩ : Tree (Bool × F8) F8 Bool Unit) (sent _) E
      (pure ⟨[(.direct (Small.pub (false, 1)) [(1, 3)], 1, 1)], (), 1, ((false, 1), ⟨3, some true, [], none⟩), ((false, 1), ⟨3, none, [], none⟩)⟩) = 1 ∧
    ∀ p k k', ¬ Holds Small.L Small.T (.inl (Small.pub p, k, k')) ∧ ∀ b, ¬ Holds Small.L Small.T (.inr b) :=
  ⟨wins_one E ⟨fun x m => Small.proofs none [] x (List.mem_singleton.1 m ▸ .head _), Small.pub, ⟨⟨_, .head _, .head _⟩, zero_le, nofun, rfl⟩,
    ⟨⟨_, .head _, .head _⟩, zero_le, fun _ => nofun, rfl⟩, nofun⟩,
    fun _ _ _ => ⟨fun h => h.1 (F8.E_key _ _ _ (h.2.1.trans h.2.2.symm)), free_safe _⟩⟩
end Agreement.Published
/-- On all tables one function gives each key that passes the verifier's check from its 56 bytes, so a lookup under such a key,
against a root over the 56 bytes, counts as accepted. -/
theorem Bytes.lookup_counts (cap : ℕ) (g) : ∃ pub : ℕ × ℕ → Bytes.Pub, (∀ x, pub x = Vole.val g (Bytes.pub (cap := cap) x.1 (Bytes.el x.2))) ∧
    ∀ p, Vole.val g (Bytes.hashed p) = true → pub p.pair = p ∧ ∀ (A N : Type) (T : Tree (ℕ × ℕ) Math.F320 A N) shown l leaves (u : Math.F320) y,
      T.Apart → (leaves.map (·.1)).Nodup → .direct p l ∈ shown → (u, y) ∈ l →
      Looks pub T shown (T.root p.pair leaves) u (p.pair, T.path y T.bits leaves) := by
  refine ⟨_, fun _ => rfl, fun p h => ?_⟩
  have e : Vole.val g (Bytes.pub (cap := cap) p.pair.1 (Bytes.el p.pair.2)) = p := by
    rw [Bytes.hashed, Vole.val_map] at h
    rw [show Bytes.el p.pair.2 = p.c from Bytes.el_num320 _]; exact of_decide_eq_true h
  refine ⟨e, fun A N T shown l leaves u y ap nd m m' => ?_⟩
  obtain ⟨a, b, -⟩ := Merkle.complete _ _ _ _ T p.pair leaves y ap nd
  exact ⟨⟨l, by dsimp only; rwa [e], by dsimp only; rwa [b]⟩, a⟩
end Vrf.Transparency
