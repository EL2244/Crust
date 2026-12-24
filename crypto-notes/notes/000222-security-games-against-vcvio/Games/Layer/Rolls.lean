import Games.Dice
import Games.Layer.Monad
/-! Programs that no oracle tells from a program with dice. -/
open Sylvanite
namespace Games
variable {Q α β : Type} {R : Q → Type}

def Rolls (c : Comp Q R α) : Prop := ∃ d : Dice Q R α, Same (dice d) c

/-- A law that dice can draw. -/
def Rolled (p : PMF α) : Prop := ∀ (Q : Type) (R : Q → Type), Rolls (Comp.sample p .pure : Comp Q R α)

theorem Rolls.pure (a : α) : Rolls (.pure a : Comp Q R α) := ⟨.pure a, .refl _⟩

theorem Rolls.bind {c : Comp Q R α} {f : α → Comp Q R β} (h : Rolls c) (hf : ∀ a, Rolls (f a)) : Rolls (c.bind f) := by
  obtain ⟨d, h⟩ := h; choose g hg using hf
  exact ⟨d.bind g, dice_bind d g ▸ h.bind hg⟩

theorem Rolls.query (q : Q) {k : R q → Comp Q R α} (h : ∀ r, Rolls (k r)) : Rolls (.query q k) :=
  Rolls.bind (c := .query q .pure) ⟨.query q .pure, .refl _⟩ h

theorem Rolls.sample {p : PMF β} (hp : Rolled p) {k : β → Comp Q R α} (h : ∀ b, Rolls (k b)) : Rolls (.sample p k) := (hp Q R).bind h

theorem Rolls.same {c c' : Comp Q R α} (h : Rolls c) (e : Same c c') : Rolls c' := let ⟨d, h⟩ := h; ⟨d, h.trans e⟩

theorem Rolls.det {c : Comp Q R α} (h : c.Det) : Rolls c := by
  induction h with
  | pure a => exact .pure a
  | query q k _ ih => exact .query q ih

theorem Rolls.sim {Q' σ} {R' : Q' → Type} {c : Comp Q R α} (h : Rolls c) {g : ∀ q, σ → Comp Q' R' (R q × σ)} (hg : ∀ q s, Rolls (g q s)) (s) :
    Rolls (c.sim g s) := by
  obtain ⟨d, h⟩ := h; choose g' hg using hg
  exact ⟨Faest.Prog.simulate (S' := ⟨Q', R'⟩) g' d s, dice_sim (S' := ⟨Q', R'⟩) g' d s ▸ h.sim hg s⟩

theorem Rolled.pure (a : α) : Rolled (PMF.pure a) := fun _ _ => (Rolls.pure a).same fun _ _ _ => by simp [Comp.run]

theorem Rolled.bind {p : PMF α} {f : α → PMF β} (h : Rolled p) (hf : ∀ a, Rolled (f a)) : Rolled (p.bind f) := fun Q R =>
  (Rolls.sample h fun a => hf a Q R).same fun _ _ _ => by simp [Comp.run]

theorem Rolled.map {p : PMF α} (h : Rolled p) (f : α → β) : Rolled (p.map f) := h.bind fun _ => .pure _

theorem Rolled.unif (α : Type) [Fintype α] [Nonempty α] : Rolled (PMF.uniformOfFintype α) := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card α = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have e := Fintype.equivFinOfCardEq hn
  have : PMF.uniformOfFintype α = (PMF.uniformOfFintype (Fin (n + 1))).map e.symm := by
    classical ext x; simp [PMF.map_apply, hn, e.eq_symm_apply]
  exact this ▸ Rolled.map (fun _ _ => ⟨.unif n .pure, .refl _⟩) _

/-- A scheme whose algorithms roll dice. -/
structure Scheme.Rolls {M PK SK S} (X : Scheme Q R M PK SK S) : Prop where
  keygen : Games.Rolls X.keygen
  sign : ∀ pk sk m, Games.Rolls (X.sign pk sk m)
  verify : ∀ pk m s, Games.Rolls (X.verify pk m s)

end Games
