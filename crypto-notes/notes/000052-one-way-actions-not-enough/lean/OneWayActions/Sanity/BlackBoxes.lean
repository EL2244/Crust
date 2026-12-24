import OneWayActions.Definitions.Actions
import OneWayActions.BlackBox.Boxes

/-!
# The black boxes give full access

A construction that is given the boxes can run the primitive, and a reduction can run the eavesdropper. So it is not for
lack of access that there is no black-box construction.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Oracle

variable {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {boxes : List Oracle}

/-- A function with values of polynomial length is efficient relative to its black box. -/
theorem efficient_boxOf {f : ∀ a, X a → Y a} (short : Bounded enc Y) : (boxOf f).Efficient f := by
  obtain ⟨N, computed, le⟩ := ((short.pull (e' := ext enc X) Sigma.fst ptree_ext).psize fun p => f p.1 p.2).exists_ptime
  have answer (p : Σ a, X a) (j : ℕ) (b : Bool) : boxOf f (encode (p, j, b)) = true ↔ (encode (f p.1 p.2))[j]? = some b := by
    simp only [boxOf, decide_eq_true_eq, encode_injective.eq_iff]
    exact ⟨by rintro ⟨_, _, _, ⟨⟩, bit⟩; exact bit, fun bit => ⟨p, j, b, rfl, bit⟩⟩
  have ask (b : Bool) := OTime.ask (O := fun _ => boxOf f) (e := ext enc fun _ : Σ a, X a => ℕ)
    (q := fun x => encode (x.1, x.2, b)) (by ptime)
  have bits := OTime.map (O := fun _ => boxOf f) (e := enc) (f := fun (p : Σ a, X a) (j : ℕ) => (encode (f p.1 p.2))[j]?)
    computed.range <| (((ask true).pair (ask false)).apply (γ := fun _ => Option Bool) fun _ is =>
      if is.1 then some true else if is.2 then some false else none).congr fun x => by
        simp only [answer]
        rcases (encode (f x.1.1 x.1.2))[x.2]? with _ | _ | _ <;> rfl
  have collect (l : List Bool) (n : ℕ) : ((List.range n).map (l[·]?)).filterMap (fun b => b) = l.take n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.filterMap_append, ih, List.take_add_one, List.map_singleton]
      cases l[n]? <;> rfl
  refine ((bits.apply (γ := fun _ => List Bool) fun _ l => l.filterMap fun b => b).congr fun p => ?_).polyTimeWith
  rw [collect, List.take_of_length_le ((codeLength_eq _).trans_le (le p))]

/-- Each of the boxes can be asked. -/
theorem Oracle.join_computes {B : Oracle} (mem : B ∈ boxes) : (join boxes).Computes B := by
  obtain ⟨address, asks⟩ : ∃ address, ∀ question, B question = join boxes (address ++ question) := by
    induction mem with
    | head => exact ⟨[false], fun _ => rfl⟩
    | tail _ _ ih => exact ⟨true :: ih.choose, ih.choose_spec⟩
  exact computes_iff.2 ((OTime.ask (O := fun _ => join boxes) (by ptime)).congr asks)

/-- For example, any action at all is efficient relative to the boxes that a construction is given. -/
theorem Action.isEfficient_boxes (A : ∀ n, Action (Equiv.Perm (Fin n))) (sampler : Sampler fun n => (A n).points)
    (length : PolyTime fun n => (A n).length) :
    IsEfficient (join [boxOf fun n (p : Equiv.Perm (Fin n) × Str (A n).length) => (A n).act p.1 p.2, boxOf sampler.run]) A :=
  have short : Bounded enc fun n => Str (A n).length := by have := length.ptime; ptime
  have parameter : PTime enc fun p : ℕ × ℕ => p.1 := PTime.self.fst
  { length
    act := (join_computes (.head _)).trans (efficient_boxOf short)
    points := ⟨fun p => law (sampler.run p), ⟨sampler.coins, sampler.run, sampler.few,
      (join_computes (.tail _ (.head _))).trans (efficient_boxOf (short.pull _ parameter)), fun _ => rfl⟩, sampler.close⟩ }

/-- A reduction can run the eavesdropper. -/
theorem Oracle.draws_guess (E : Oracle) {coins : α → ℕ} (few : PolyTime coins) :
    (join (E :: boxes)).Draws (E.guess coins) := by
  have question : PTime (ext enc fun a => Str (coins a)) fun p => encode (p.1, p.2) := by ptime
  have guess := (OTime.ask (O := fun _ => E) question).apply (γ := fun _ => F2) fun _ b => if b then 1 else 0
  exact (join_computes (.head _)).draws ⟨coins, _, few, efficient_iff.2 guess, fun _ => rfl⟩

end OneWayActions
