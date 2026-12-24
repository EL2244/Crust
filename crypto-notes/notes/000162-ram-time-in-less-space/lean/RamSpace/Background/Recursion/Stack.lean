import RamSpace.Background.Recursion.Flowcharts

/-!
# An interpreter with a stack of frames

Its state consists of the registers, the current frame and the frames of the paused calls. Each step is computed in
small space, and the state is never larger than the registers and a constant times the cost of the run.
-/

namespace RamSpace

open Proc Flowchart

/-! ## The list of the paused frames -/

namespace Paused

variable {F : Type}

def cost (c : F → ℕ) (l : List F) : ℕ := (l.map fun f => c f + 1).sum

theorem cost_cons (c : F → ℕ) (f : F) (l : List F) : cost c (f :: l) = c f + 1 + cost c l := rfl

variable [Numbered F]

def number : List F → ℕ
  | [] => 0
  | f :: rest => pairNumber (num f) (number rest) + 1

/-- A stack is stored as a nest of pairs. The instance is scoped, since strings of bits have a numbering of their own. -/
scoped instance : Numbered (List F) where
  num := number
  num_injective l := by
    induction l with
    | nil => rintro (_ | _) h; exacts [rfl, nomatch h]
    | cons f l ih =>
      rintro (_ | _) h
      · exact nomatch h
      · have := pairNumber_inj (Nat.succ.inj h)
        exact congrArg₂ _ (num_injective this.1) (ih this.2)

theorem size_le {c : F → ℕ} {k : ℕ} (h : ∀ f, size f ≤ k * (c f + 1)) : ∀ l : List F, size l ≤ (2 * k + 2) * cost c l
  | [] => le_rfl
  | f :: l => by
    have : size (f :: l) ≤ size (f, l) + 1 := natSize_add_le _ 1
    rw [cost_cons]
    linarith [size_pair_le f l, h f, size_le h l, Nat.zero_le (c f)]

end Paused

open scoped Paused

/-! ## The interpreter -/

namespace Flowchart

variable {G C β : Type} (U : Flowchart G C β) (enter : C → U.Frame)

/-- One step of the interpreter. A call with the argument `c` starts in the frame `enter c`. -/
def tick (x : G × U.Frame × List U.Frame) : G × U.Frame × List U.Frame :=
  (U.step x.2.1 x.1).elim (fun _ => (x.1, x.2.2.next?.getD x.2))
    fun m => (m.1, m.2.1.elim (m.2.2, x.2.2) fun c => (enter c, m.2.2 :: x.2.2))

variable {U enter} [Numbered G] [Numbered C] {body : C → Proc G C Unit}

/-- The interpreter follows a run, on top of any paused calls. -/
theorem Ends.settles {total room s : ℕ} {post} {r : β} {g g' : G} {f : U.Frame}
    (calls : ∀ {c g g' s}, Runs body (body c) g () g' s → ∃ r, U.Ends body (size c + s) r g' (enter c) g)
    (small : ∀ (g : G) f (l : List U.Frame), U.cost f + Paused.cost U.cost l ≤ total → size (g, f, l) ≤ room)
    (h : U.Ends body s r g' f g) (l : List U.Frame) (le : s + Paused.cost U.cost l ≤ total)
    (after : ∀ f', size (g', f', l) ≤ room → U.step f' g' = .inl r → Settles (U.tick enter) room post (g', f', l)) :
    Settles (U.tick enter) room post (g, f, l) := by
  induction s using Nat.strong_induction_on generalizing r g g' f l with
  | _ s inner =>
    induction h with
    | done fits eq => exact after _ (small _ _ _ (by omega)) eq
    | move fits eq _ ih => exact .later (small _ _ _ (by omega)) (by rwa [tick, eq])
    | @call f g f₁ g₁ g₂ c s' fits eq run lt _ ih =>
      obtain ⟨_, callee⟩ := calls run
      refine .later (small _ _ _ (by omega)) ?_
      rw [tick, eq]
      exact inner _ (by omega) callee (f₁ :: l) (by rw [Paused.cost_cons]; omega)
        fun f' fits returns => .later fits (by rwa [tick, returns])

end Flowchart

namespace Context

variable {α : Type} {Γ : Context α} {G C β : α → Type} [∀ a, Numbered (G a)] [∀ a, Numbered (C a)] [∀ a, Numbered (β a)]

@[local space_rule] theorem Computes.push {f : ∀ a, β a} {l : ∀ a, List (β a)} (hf : Γ.Computes f) (hl : Γ.Computes l) :
    Γ.Computes fun a => f a :: l a := (hf.pair hl).num.succ

@[local space_rule] theorem Computes.pop {l : ∀ a, List (β a)} (h : Γ.Computes l) : Γ.Computes fun a => (l a).next? :=
  h.of_num fun a => by cases l a <;> rfl

/-- The result of a flowchart that serves its own calls is computed in the space of the registers and the stack. -/
theorem Follows.computes {U : ∀ a, Flowchart (G a) (C a) (β a)} (hU : Γ.Follows U) {enter : ∀ a, C a → (U a).Frame}
    (henter : (Γ.ext C).Computes fun q => enter q.1 q.2) {body : ∀ a, C a → Proc (G a) (C a) Unit}
    (calls : ∀ a {c g g' s}, Runs (body a) (body a c) g () g' s → ∃ r, (U a).Ends (body a) (size c + s) r g' (enter a c) g)
    {g g' : ∀ a, G a} {r : ∀ a, β a} {s m : α → ℕ} (ends : ∀ a, (U a).Ends (body a) (s a) (r a) (g' a) (U a).start (g a))
    (hs : Γ.Fits s) (room : Γ.Fits m) (small : ∀ a (g : G a), size g ≤ m a) (hg : Γ.Computes g) : Γ.Computes r := by
  obtain ⟨k, compact⟩ := hU.compact
  have settles (a : α) : Settles ((U a).tick (enter a)) (2 * m a + (2 * k + 2) * (s a + 1))
      (fun x => (U a).step x.2.1 x.1 = .inl (r a)) (g a, (U a).start, []) := by
    refine (ends a).settles (calls a) (fun g f l le => ?_) [] le_rfl fun f fits eq => .here fits (by rw [tick, eq]; rfl) eq
    replace le : (2 * k + 2) * ((U a).cost f + Paused.cost (U a).cost l) ≤ (2 * k + 2) * s a := Nat.mul_le_mul_left _ le
    linarith [size_pair_le g (f, l), size_pair_le f l, small a g, compact a f, Paused.size_le (compact a) l,
      Nat.zero_le ((U a).cost f)]
  have step : (Γ.ext fun a => G a × (U a).Frame × List (U a).Frame).Computes fun q => (U q.1).tick (enter q.1) q.2 := by
    have := henter.pull (((Extends.refl.weaken (δ := fun a => G a × (U a).Frame × List (U a).Frame)).weaken
      (δ := fun q => G q.1 × Option (C q.1) × (U q.1).Frame)).lift C)
    dsimp only [tick] at this ⊢
    space
  obtain ⟨x, hx, final⟩ := Computes.of_settles settles (by space) (hg.pair (hU.start.pair (Computes.const 0))) step
  exact ((hU.step hx.snd.fst hx.fst).num.div (.const 2)).of_num fun a => by
    rw [final]
    exact (Nat.mul_div_cancel_left _ two_pos).symm

end Context

end RamSpace
