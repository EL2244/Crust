import Vrf.Hash.Lottery.Proof.Hidden
import Vrf.Hash.Lottery.Proof.Seen
/-! # Witnesses and pins for the law and for secrecy -/
noncomputable section
namespace Vrf.Hash.Lottery.Witness
open Classical Common Quantum Quantum.Textbook
/-- The ideal lottery keeps the first m successes of a window, and numbers them. -/
def Picks (y z : Node) : Prop := (small 2 half).pick 4 0 [none, some y, some z, some y] = [⟨5, 0, y⟩, ⟨6, 1, z⟩]
/-- Gaps at the fractions 1/2 and 0 and at the largest one. In the first row the powers vanish after 177,152 slots. -/
def Gaps : Prop := oneBeacon.gap (fun i => if i = 0 then 128 else 0) = 692 ∧ oneBeacon.gap 0 = 177152 ∧
  oneBeacon.gap (fun _ => 255) = 0 ∧ oneChain.gap 0 = 1
/-- Painting asks for the gap that the candidates show, gives their outputs, and leaves unread cells free. -/
def Paints (y : Node) : Prop := let T := small 2 half; let l : List Candidate := [⟨1, 0, y⟩]
  T.paint l (T.cell false ⟨0, 0⟩) (T.start 0) = .inr (2, 1) ∧ T.paint l (T.cell true ⟨0, 0⟩) (T.start 0) = .inl y ∧
  T.paint l (T.cell false ⟨0, 1⟩) (T.start 0) = .inr (0, 0)
/-- The chain tree's simulator meets the premise. The attackers on the variants are counted, and their gains of 1/2 and 1/4
pass the bound, while on the lottery itself they gain nothing of size. -/
def Bites : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X), let T := small 2 half
  T.Total e (Secrecy.chainLayout e T.shape 1 false).sim ∧ ∀ A ∈ [seer e, reader e], Delay.Plays Sum.isLeft 0 0 32 A ∧
    |T.real e (fun _ _ => 0) A - (T.named e fun _ _ => 0).ideal T A| ≤ 2 ^ (-240 : ℤ)
/-- A simulator that keeps what it was last handed. -/
def spy (X : Type) (n : ℕ) : Terms.Sim X n := ⟨Terms.Held n, Empty, fun _ => Unit, nofun, pure (0, fun _ => []),
  fun _ _ L => pure (0, L), fun _ s => s, fun _ _ _ L => pure ((0, []), L)⟩
/-- The owner and slot of a request that is answered by a ticket. -/
def ticketed {X : Type} {T : Terms} {n : ℕ} : (x : X ⊕ T.Ask n) → Two (fun _ => Node) (T.Reply n) x → Option (Fin n × ℕ)
  | .inr (.claim i t _), some _ => some (i, t)
  | _, _ => none
/-- The ideal game draws a lottery for each owner, with all bounds at 0. It hands on only what lies below the bounds. Only a
ticket moves a bound, that of its owner and chain, to the slot after its own. -/
def Views : Prop := ∀ (X : Type) (T : Terms) (n : ℕ), let G := (spy X n).game T
  G.first () = (fun L => (0, fun _ => [], [], L, fun _ _ => 0)) <$> sample (each n fun _ => T.lottery) ∧
  ∀ x σ l L upto, ∃ r σ' l' upto', G.host x (σ, l, L, upto) = pure (r, σ', l', L, upto') ∧ (σ' = σ ∨ σ' = T.below L upto') ∧
    ∀ j k, upto' j k = upto j k ∨ ∃ t, ticketed x r = some (j, t) ∧ k = T.chain t ∧ upto' j k = t + 1
/-- Two owners hold the same candidates in the third row. A ticket of the first for slot 2^17 + 5 shows its slots of the second
chain up to that one, then and at the next hash. It shows nothing of the first chain, nor of the other owner. -/
def Apart (y : Node) : Prop := ∀ (X : Type) (x : X), let G := (spy X 2).game eightChains; let l := List.replicate (2 ^ 20) y
  let L (_ : Fin 2) : List Candidate := [⟨3, 0, y⟩, ⟨2 ^ 17 + 1, 0, y⟩, ⟨2 ^ 17 + 5, 1, y⟩, ⟨2 ^ 17 + 9, 2, y⟩]
  let view : Terms.Held 2 := ![[⟨2 ^ 17 + 1, 0, y⟩, ⟨2 ^ 17 + 5, 1, y⟩], []]
  ∃ upto, G.host (.inr (.claim 0 ⟨2 ^ 17 + 5, by decide⟩ thousandth)) (fun _ => [], l, L, fun _ _ => 0) =
    pure (some (y, 0, []), view, l, L, upto) ∧ G.host (.inl x) (fun _ => [], l, L, upto) = pure (0, view, l, L, upto)
def Kinds : Prop := ∀ (X : Type) (T : Terms) (n : ℕ), Nonempty (Terms.Sim X n) ∧ Nonempty (T.Player n X) ∧ Nonempty (T.Ask n)
theorem picks (y z) : Picks y z := by simp [Picks, Terms.pick, small]
theorem gaps : Gaps := by unfold Gaps; decide +kernel
theorem paints (y) : Paints y := by
  unfold Paints
  intro T l
  have s : T.shows l (T.start 0) = 1 := T.shows_eq (by decide) (by simp [l]) (by simp [l])
  have n : T.next (T.start 0) 1 = ⟨2, 0⟩ := by simp [T, Terms.next, Terms.lands, Terms.start, small]
  refine ⟨?_, ?_, ?_⟩ <;> rw [T.paint_eq, if_pos (by decide), s]
  · rw [if_pos (by rfl), show T.ends (T.start 0) - (T.start 0).slot = 2 by decide]
  · rw [if_neg (by decide)]; exact if_pos ⟨by decide, rfl⟩
  · rw [if_neg (by decide), n, T.paint_eq, if_neg (by decide)]; exact if_neg (by decide)
theorem bites : Bites := fun X e => ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, fun A hA => by
  have p : Delay.Plays Sum.isLeft 0 0 32 A := (Delay.playsAll ..).1 A 32 fun k => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl
    exacts [((loseSecret X e).1 k).1, ((loseSecret X e).1 k).2]
  refine ⟨p, ((hidden X _ 1 e _).2 A 0 0 32 p).trans ?_⟩
  simp only [small, Terms.shape, Terms.per, Terms.slip, show (2 : ℝ) ^ 257 = 2 ^ 256 * 2 from pow_succ ..]; norm_num⟩
theorem kinds : Kinds := fun _ _ _ => ⟨⟨⟨Unit, Empty, fun _ => Unit, nofun, pure (0, ()), fun _ _ _ => pure (0, ()), fun _ _ => (),
  fun _ _ _ _ => pure ((0, []), ())⟩⟩, ⟨fun _ => pure True⟩, ⟨.beacon 0⟩⟩
theorem views : Views := fun X T n => by
  refine ⟨rfl, ?_⟩
  rintro (x | b | ⟨i, t⟩ | ⟨i, t, r⟩) σ l L upto
  · exact ⟨_, _, _, _, rfl, .inr rfl, fun _ _ => .inl rfl⟩
  · exact ⟨_, _, _, _, rfl, .inl rfl, fun _ _ => .inl rfl⟩
  · exact ⟨_, _, _, _, rfl, .inl rfl, fun _ _ => .inl rfl⟩
  · simp only [Terms.Sim.game]
    split
    · split
      · refine ⟨_, _, _, _, rfl, .inr rfl, fun j k => ?_⟩
        by_cases h : j = i ∧ k = T.chain t
        · rw [if_pos h]
          exact (max_choice ..).imp id fun m => ⟨t, by rw [h.1]; rfl, h.2, m⟩
        · exact .inl (if_neg h)
      · exact ⟨_, _, _, _, rfl, .inl rfl, fun _ _ => .inl rfl⟩
    · exact ⟨_, _, _, _, rfl, .inl rfl, fun _ _ => .inl rfl⟩
theorem apart (y) : Apart y := fun X x => by
  intro G l L view
  let t : Fin eightChains.slots := ⟨2 ^ 17 + 5, by decide⟩
  let upto (j : Fin 2) (k : ℕ) : ℕ := if j = 0 ∧ k = eightChains.chain t then max 0 (t + 1) else 0
  have v : eightChains.below L upto = view := by
    funext i; fin_cases i <;> simp [L, view, upto, t, Terms.below, Terms.chain, Terms.per, eightChains, row]
  have f : (L 0).find? (·.slot = t.val) = some ⟨2 ^ 17 + 5, 1, y⟩ := by simp [L, t]
  have ok : eightChains.Due l t ∧ eightChains.allows thousandth ∧ eightChains.admits thousandth y := by
    refine ⟨by rw [Terms.Due, List.length_replicate]; decide, by decide, ?_⟩
    have := Terms.val_lt y; exact decide_eq_true (show val y * (1 * 1000) / 2 ^ 256 < 1 * 1000 by omega)
  refine ⟨upto, ?_, by rw [← v]; rfl⟩
  show G.host (.inr (.claim 0 t thousandth)) _ = _
  simp only [G, Terms.Sim.game, f, if_pos ok]
  rw [← v]; rfl
theorem secretWitnesses : (∀ y z, Picks y z) ∧ Gaps ∧ (∀ y, Paints y) ∧ Bites ∧ Views ∧ (∀ y, Apart y) ∧ Kinds :=
  ⟨picks, gaps, paints, bites, views, apart, kinds⟩
end Vrf.Hash.Lottery.Witness
