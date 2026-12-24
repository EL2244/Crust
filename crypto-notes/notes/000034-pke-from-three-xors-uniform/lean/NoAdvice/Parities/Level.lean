import NoAdvice.Parities.Generator
import NoAdvice.Parities.Walk
import ThreeXors.AnyPredicate.NoisyParities.CircuitForOneLevel

/-! # One level of a generator without noise

A level applies the predicate bit by bit to key words of h bits, and feeds each result to the walk. Hybrid t stops the
walk after t steps. To pass to the next hybrid, the reduction takes one full step in the direction of its challenge: a
uniform bit leaves the distribution where it is, and a noisy sample moves it as the walk does. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Pke Unif NoisyParity

namespace Level
variable {Θ W I : Type} {k u h h' r b z : ℕ} (P : V k → F2) (place : W → I → Fin k → V u)

/-- The word at position i, for the key words x and the shift s. -/
def word (w : W) (x : V u → V h) (s : V h) (i : I) : V h := mix P s fun j => x (place w i j)

/-- The public index, and a sample for each word. -/
def hybrid (draw : V h → Θ → V h') (ω : W × (V u → V h) × V h × (I → Θ)) : W × (I → V h') :=
  (ω.1, fun i => draw (word P place ω.1 ω.2.1 ω.2.2.1 i) (ω.2.2.2 i))

/-- The reduction takes step t in the direction of its challenge q. -/
def reduction (big : V h → F2 → Θ → V h') (t : Fin h) (ξ : (V u → V h) × V h × (I → Θ)) (q : W × (I → F2)) :
    W × (I → V h') :=
  (q.1, fun i => big (word P place q.1 ξ.1 ξ.2.1 i) (ξ.2.1 t + q.2 i) (ξ.2.2 i))

variable [Finite Θ] [Nonempty Θ] [Finite W] [Nonempty W] [Fintype I] {draw : ℕ → V h → Θ → V h'}
  {big : ℕ → V h → F2 → Θ → V h'} {D : V h → V h'} (walk : IsWalk r b z draw big D)
include walk

theorem law_first : law (hybrid P place (draw 0)) = unif _ :=
  law_pair_unif (X := fun w : W => w)
    (Y := fun w (p : (V u → V h) × V h × (I → Θ)) i => draw 0 (word P place w p.1 p.2.1 i) (p.2.2 i)) law_id fun w =>
    law_prod_const fun x => law_prod_const (X := fun (p : V h × (I → Θ)) i => draw 0 (word P place w x p.1 i) (p.2 i))
      fun s => law_pi_unif (X := fun i => draw 0 (word P place w x s i)) fun _ => walk.start _

/-- A uniform challenge gives hybrid t. -/
theorem law_uniform (t : Fin h) : law (hybrid P place (draw t)) =
    law fun p : ((V u → V h) × V h × (I → Θ)) × W × (I → F2) => reduction P place (big t) t p.1 p.2 := by
  let Y (ω : W × (V u → V h) × V h × (I → F2 × Θ)) : W × (I → V h') :=
    (ω.1, fun i => big t (word P place ω.1 ω.2.1 ω.2.2.1 i) (ω.2.2.1 t + (ω.2.2.2 i).1) (ω.2.2.2 i).2)
  refine Eq.symm ((law_equiv (⟨fun p => (p.2.1, p.1.1, p.1.2.1, fun i => (p.2.2 i, p.1.2.2 i)),
    fun ω => ((ω.2.1, ω.2.2.1, fun i => (ω.2.2.2 i).2), ω.1, fun i => (ω.2.2.2 i).1), fun _ => rfl, fun _ => rfl⟩ :
      (((V u → V h) × V h × (I → Θ)) × W × (I → F2)) ≃ (W × (V u → V h) × V h × (I → F2 × Θ))) Y).trans ?_)
  exact lv_congr fun w x s => law_comp_congr
    (law_pi_congr (X := fun i (q : F2 × Θ) => big t (word P place w x s i) (s t + q.1) q.2)
      (Y := fun i => draw t (word P place w x s i)) fun i =>
      (law_comp_fst (e := fun (_ : Θ) (y : F2) => s t + y) (fun _ => law_add_left _)
        fun q : F2 × Θ => big t (word P place w x s i) q.1 q.2).trans (walk.fair t _)) fun o => (w, o)

/-- Noisy samples give hybrid t + 1. The key of the challenge takes the place of bit t of the key words. -/
theorem law_noisy (t : Fin h) : law (hybrid P place (draw (t + 1))) =
    law fun p : ((V u → V h) × V h × (I → Θ)) × W × (V u → F2) × (I → Fin (b + 1)) =>
      reduction P place (big t) t p.1 (p.2.1, lab P r (place p.2.1) p.2.2.1 p.2.2.2) := by
  classical
  let step (v : V h) (q : Fin (b + 1) × Θ) : V h' := big t v (v t + nz r q.1) q.2
  have steps : law (hybrid P place step) = law (hybrid P place (draw (t + 1))) :=
    lv_congr fun w x s => law_comp_congr (law_pi_congr (X := fun i => step (word P place w x s i))
      (Y := fun i => draw (t + 1) (word P place w x s i)) fun _ => walk.noisy t _) fun o => (w, o)
  let X (ω : W × ((V u → V h) × (V u → F2)) × V h × (I → Fin (b + 1) × Θ)) :=
    hybrid P place step (ω.1, lv_set t ω.2.1.1 ω.2.1.2, ω.2.2)
  have key : law X = law (hybrid P place step) :=
    law_prod_congr fun w => law_comp_fst (e := fun _ (p : (V u → V h) × (V u → F2)) => lv_set t p.1 p.2)
      (fun _ => lv_law_set t) fun ω => hybrid P place step (w, ω)
  rw [← steps, ← key, ← law_equiv (⟨fun p => (p.2.1, (p.1.1, p.2.2.1), p.1.2.1, fun i => (p.2.2.2 i, p.1.2.2 i)),
    fun ω => ((ω.2.1.1, ω.2.2.1, fun i => (ω.2.2.2 i).2), ω.1, ω.2.1.2, fun i => (ω.2.2.2 i).1),
    fun _ => rfl, fun _ => rfl⟩ : (((V u → V h) × V h × (I → Θ)) × W × (V u → F2) × (I → Fin (b + 1))) ≃
      (W × ((V u → V h) × (V u → F2)) × V h × (I → Fin (b + 1) × Θ))) X]
  refine law_congr fun ⟨⟨x, s, θ⟩, w, y, dice⟩ => Prod.ext rfl (funext fun i => ?_)
  show big t (word P place w (lv_set t x y) s i) (word P place w (lv_set t x y) s i t + nz r (dice i)) (θ i) =
    big t (word P place w x s i) (s t + (P (fun j => y (place w i j)) + nz r (dice i))) (θ i)
  have earlier : big t (word P place w (lv_set t x y) s i) = big t (word P place w x s i) := walk.reads _ _ _
    fun l lt => congrArg (fun v => s l + P v) (funext fun _ => Function.update_of_ne (Fin.ne_of_val_ne lt.ne) ..)
  have now : word P place w (lv_set t x y) s i t = s t + P fun j => y (place w i j) :=
    congrArg (fun v => s t + P v) (funext fun _ => Function.update_self ..)
  rw [earlier, now, add_assoc]

end Level

variable {α : Type} {e : α → Unif.Tree}

@[ptime] theorem ptime_mix {k : ℕ} (P : V k → F2) {h : α → ℕ} {s : ∀ a, V (h a)} {x : ∀ a, Fin k → V (h a)}
    (hs : PTime e s) (hx : PTime e x) : PTime e fun a => mix P (s a) (x a) := by
  have := hs.listed
  unfold mix
  ptime

variable [HasInput α]

/-- The sampler `draw` turns noisy samples with advantage ε into words with advantage hε. -/
def RemovesNoise (e : α → Unif.Tree) (r b : ℕ) {h h' : α → ℕ} (Θ : CoinSpace α)
    (draw : ∀ a, V (h a) → Θ.T a → V (h' a)) : Prop :=
  ∀ {k : ℕ} (P : V k → F2) {u : α → ℕ} {W I : α → Type} [∀ a, Coded (W a)] [∀ a, Finite (W a)] [∀ a, Nonempty (W a)]
    [∀ a, Coded (I a)] [∀ a, Fintype (I a)] (place : ∀ a, W a → I a → Fin k → V (u a)) {ε : α → ℝ},
    LogSize e u → Listed e I → PTime (ext e W) (fun p => place p.1 p.2) → (∀ a, 0 ≤ ε a) →
    Advantage e ε (fun a => law fun ω : W a × (V (u a) → F2) × (I a → Fin (b + 1)) =>
      (ω.1, lab P r (place a ω.1) ω.2.1 ω.2.2)) (fun _ => unif _) →
    Advantage e (fun a => h a * ε a) (fun a => law (Level.hybrid P (place a) (draw a))) fun _ => unif _

/-- **Lemma 11.1(b).** There is a computed sampler that removes noise and is nearly a function D. -/
theorem exists_level {r b : ℕ} {h h' z : α → ℕ} (noise : 2 * r ≤ b) (hh : LogSize e h) (hh' : LogSize e h')
    (long : ∀ a, 16 * (b + 1) ^ 2 * (h' a + z a) ≤ h a) :
    ∃ (Θ : CoinSpace α) (draw : ∀ a, V (h a) → Θ.T a → V (h' a)) (D : ∀ a, V (h a) → V (h' a)), Listed e Θ.T ∧
      PTime e draw ∧ PTime e D ∧ (∀ a, ((unif (V (h a) × Θ.T a)).pr fun q => draw a q.1 q.2 ≠ D a q.1) ≤ 1 / 2 ^ z a) ∧
      RemovesNoise e r b Θ draw := by
  obtain ⟨Θ, draw, big, D, hΘ, hdraw, hbig, hD, walk⟩ := exists_walk noise hh hh' long
  refine ⟨Θ, fun a => draw a (h a), D, hΘ, hdraw.subst (f := draw) hh.ptime, hD, fun a => (walk a).rare, ?_⟩
  intro k P u W I _ _ _ _ _ place ε hu hI hplace pos weak
  have := hh.ptime
  have := hu.cube
  have := Coins.of_listed hΘ
  refine (Advantage.chain (H := fun a t => law (Level.hybrid P (place a) (draw a t))) hh.ptime ?_).symm.congr
    (fun _ => rfl) fun a => (Level.law_first P (place a) (walk a)).symm
  exact (Advantage.draw_map (e := ext e fun a => Fin (h a)) (Y := fun p (q : W p.1 × (I p.1 → F2)) => q)
    (weak.pull (e' := ext e fun a => Fin (h a)) Sigma.fst ptree_ext) (fun p => pos p.1)
    (fun p => Level.reduction P (place p.1) (big p.1 p.2) p.2) (by ptime)
    (by unfold Level.reduction Level.word; ptime)).symm.congr
    (fun p => Level.law_uniform P (place p.1) (walk p.1) p.2) fun p => Level.law_noisy P (place p.1) (walk p.1) p.2

end NoAdvice
