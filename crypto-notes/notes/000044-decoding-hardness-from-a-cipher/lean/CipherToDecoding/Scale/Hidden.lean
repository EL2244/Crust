import CipherToDecoding.Scale.Alike

/-!
# Pseudorandomness given side information

This file has the two basic hybrid arguments: one for independent pads that are added to each other in a triangular
pattern, and one for many keys that are used on the same inputs.
-/

namespace CipherToDecoding
open Complexity Cryptography Filter

variable {A J K K' Ω X Y Z X' Y' : ℕ → Type} [∀ s, Bits (X s)] [∀ s, Bits (Y s)] [∀ s, Bits (Z s)] [∀ s, Bits (X' s)]
  [∀ s, Bits (Y' s)]

/-- Many independent keys on one input. If for each `j` two easy keyed functions are indistinguishable on a random
input, then so are the two lists of their values. -/
theorem Alike.shared [∀ s, Fintype (J s)] [Few J] (μ : ∀ s, Law (X s)) {key : ∀ s, J s → Law (K s)}
    {key' : ∀ s, J s → Law (K' s)} {F : ∀ s, J s → K s → X s → Y s} {F' : ∀ s, J s → K' s → X s → Y s}
    (easy : ∀ (j : ∀ s, J s) (k : ∀ s, K s), Easy fun s => F s (j s) (k s))
    (easy' : ∀ (j : ∀ s, J s) (k : ∀ s, K' s), Easy fun s => F' s (j s) (k s))
    (h : ∀ j : ∀ s, J s, (fun s => (key s (j s)).bind fun k => (μ s).map fun x => (x, F s (j s) k x)) ≋
      fun s => (key' s (j s)).bind fun k => (μ s).map fun x => (x, F' s (j s) k x)) :
    (fun s => (Law.pi (key s)).bind fun k => (μ s).map fun x => (x, fun j => F s j (k j) x)) ≋
      fun s => (Law.pi (key' s)).bind fun k => (μ s).map fun x => (x, fun j => F' s j (k j) x) := by
  classical
  refine (Alike.hybrid (J := J) (fun _ _ => 0)
    (fun s U => (Law.pi (key s)).bind fun k => (Law.pi (key' s)).bind fun k' =>
      (μ s).map fun x => (x, fun j => if j ∈ U then F s j (k j) x else F' s j (k' j) x)) fun j U new _ => ?_).congr
    (fun s => by simp [Law.bind_const]) fun s => by simp [Law.bind_const]
  let fill (s) (k : J s → K s) (k' : J s → K' s) (p : X s × Y s) : X s × (J s → Y s) :=
    (p.1, fun i => if i = j s then p.2 else if i ∈ U s then F s i (k i) p.1 else F' s i (k' i) p.1)
  have easy_fill (k : ∀ s, J s → K s) (k' : ∀ s, J s → K' s) : Easy fun s => fill s (k s) (k' s) :=
    Easy.id.fst.prodMk (.pi fun i => .cases _ Easy.id.snd
      (.cases _ ((easy i fun s => k s (i s)).comp Easy.id.fst) ((easy' i fun s => k' s (i s)).comp Easy.id.fst)))
  refine (Alike.bind (fun s => (Law.pi (key s)).prod (Law.pi (key' s)))
    (f := fun s k => ((key s (j s)).bind fun k => (μ s).map fun x => (x, F s (j s) k x)).map (fill s k.1 k.2))
    (g := fun s k => ((key' s (j s)).bind fun k => (μ s).map fun x => (x, F' s (j s) k x)).map (fill s k.1 k.2))
    fun k _ => (h j).map (easy_fill _ _)).congr (fun s => Law.ext' fun φ => ?_) fun s => Law.ext' fun φ => ?_
  all_goals simp only [Law.ex_bind, Law.ex_map, Law.ex_prod]
  · rw [Law.ex_pi_update (key s) (j s)]
    refine Law.ex_congr _ fun k => (Law.ex_comm _ _ _).trans <| Law.ex_congr _ fun k' => Law.ex_congr _ fun a =>
      Law.ex_congr _ fun x => congrArg (fun y => φ (x, y)) (funext fun i => ?_)
    by_cases hi : i = j s <;> simp [hi]
  · refine Law.ex_congr _ fun k => ?_
    rw [Law.ex_pi_update (key' s) (j s)]
    refine Law.ex_congr _ fun k' => Law.ex_congr _ fun a =>
      Law.ex_congr _ fun x => congrArg (fun y => φ (x, y)) (funext fun i => ?_)
    by_cases hi : i = j s <;> simp [hi, new s]

variable [∀ s, Finite (Y s)] [∀ s, Nonempty (Y s)] [∀ s, Finite (Y' s)] [∀ s, Nonempty (Y' s)]

/-- For `(x, y)` drawn from `μ`, the value `y` is pseudorandom given `x`. -/
def Hidden (μ : ∀ s, Law (X s × Y s)) : Prop := μ ≋ fun s => ((μ s).map Prod.fst).prod (unif (Y s))

namespace Hidden
variable {μ ν : ∀ s, Law (X s × Y s)}

theorem alike (h : Hidden μ) : μ ≋ fun s => ((μ s).map Prod.fst).prod (unif (Y s)) := h

theorem of_alike_prod {π : ∀ s, Law (X s)} (h : μ ≋ fun s => (π s).prod (unif (Y s))) : Hidden μ := by
  refine h.trans ((Alike.bind (fun s => unif (Y s)) (f := fun s u => ((π s).prod (unif (Y s))).map fun p => (p.1, u))
    (g := fun s u => (μ s).map fun p => (p.1, u)) fun u _ => h.symm.map (Easy.id.fst.prodMk (.const u))).congr
    (fun s => Law.ext' fun φ => ?_) fun s => Law.ext' fun φ => ?_)
  all_goals
    simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_const]
    exact Law.ex_comm _ _ _

theorem of_alike (h : Hidden ν) (alike : μ ≋ ν) : Hidden μ := of_alike_prod (alike.trans h)

theorem congr (h : Hidden ν) (e : ∀ s, μ s = ν s) : Hidden μ := h.of_alike (.of_eq e)

theorem bind (ρ : ∀ s, Law (A s)) {f : ∀ s, A s → Law (X s × Y s)}
    (h : ∀ a : ∀ s, A s, (∀ s, a s ∈ (ρ s).support) → Hidden fun s => f s (a s)) : Hidden fun s => (ρ s).bind (f s) :=
  of_alike_prod ((Alike.bind ρ (g := fun s a => ((f s a).map Prod.fst).prod (unif (Y s))) h).congr (fun _ => rfl)
    fun _ => (Law.bind_prod_left _ _ _).symm)

theorem bind_of_good (ρ : ∀ s, Law (A s)) {f : ∀ s, A s → Law (X s × Y s)} (good : ∀ s, A s → Prop)
    (rare : Negl fun s => (ρ s).pr (¬good s ·))
    (h : ∀ a : ∀ s, A s, (∀ s, a s ∈ (ρ s).support) → (∀ᶠ s in atTop, good s (a s)) → Hidden fun s => f s (a s)) :
    Hidden fun s => (ρ s).bind (f s) :=
  of_alike_prod ((Alike.bind_of_good ρ (g := fun s a => ((f s a).map Prod.fst).prod (unif (Y s))) good rare h).congr
    (fun _ => rfl) fun _ => (Law.bind_prod_left _ _ _).symm)

/-- The side information may be processed in any easy way, and the hidden value in any easy way that keeps a uniform
value uniform. -/
theorem map (h : Hidden μ) {f : ∀ s, X s → X' s} {g : ∀ s, X s × Y s → Y' s} (hf : Easy f) (hg : Easy g)
    (uniform : ∀ᶠ s in atTop, ∀ x, (law fun y => g s (x, y)) = unif (Y' s)) :
    Hidden fun s => (μ s).map fun p => (f s p.1, g s p) := by
  refine of_alike_prod (π := fun s => (μ s).map fun p => f s p.1)
    ((Alike.map h ((hf.comp Easy.id.fst).prodMk hg)).trans (.of_eventually_eq (uniform.mono fun s uniform => ?_)))
  refine Law.ext' fun φ => ?_
  simp only [Law.ex_map, Law.ex_prod]
  exact Law.ex_congr _ fun p => ex_unif_comp (uniform p.1) fun y => φ (f s p.1, y)

theorem map_side (h : Hidden μ) {f : ∀ s, X s → X' s} (hf : Easy f) :
    Hidden fun s => (μ s).map fun p => (f s p.1, p.2) :=
  h.map hf Easy.id.snd (.of_forall fun _ _ => law_id)

theorem snd (h : Hidden μ) : (fun s => (μ s).map Prod.snd) ≋ fun s => unif (Y s) :=
  (Alike.map h Easy.id.snd).congr (fun _ => rfl) fun _ => (Law.prod_map_snd _ _).symm

/-- Two independent pads remain jointly pseudorandom when the first is added to a function of the second draw. -/
theorem pair {Ω' : ℕ → Type} [∀ s, AddCommGroup (Y s)] [∀ s, LinearBits (Y s)] [Short Y] {μ : ∀ s, Law (Ω s)}
    {μ' : ∀ s, Law (Ω' s)} {x : ∀ s, Ω s → X s} {y : ∀ s, Ω s → Y s} {x' : ∀ s, Ω' s → X' s} {y' : ∀ s, Ω' s → Y' s}
    (h : Hidden fun s => (μ s).map fun ω => (x s ω, y s ω)) (h' : Hidden fun s => (μ' s).map fun ω => (x' s ω, y' s ω))
    (g : ∀ s, Ω' s → Y s) :
    Hidden fun s => ((μ s).prod (μ' s)).map fun ω => ((x s ω.1, x' s ω.2), (y s ω.1 + g s ω.2, y' s ω.2)) := by
  have first := Alike.bind μ'
    (f := fun s ω' => ((μ s).map fun ω => (x s ω, y s ω)).map fun p => ((p.1, x' s ω'), (p.2 + g s ω', y' s ω')))
    (g := fun s ω' => (((μ s).map (x s)).prod (unif (Y s))).map fun p => ((p.1, x' s ω'), (p.2 + g s ω', y' s ω')))
    fun ω' _ => Alike.map h ((Easy.id.fst.prodMk (.const _)).prodMk ((Easy.id.snd.add (.const _)).prodMk (.const _)))
  have second := Alike.bind (fun s => ((μ s).map (x s)).prod (unif (Y s)))
    (f := fun s p => ((μ' s).map fun ω => (x' s ω, y' s ω)).map fun q => ((p.1, q.1), (p.2, q.2)))
    (g := fun s p => (((μ' s).map (x' s)).prod (unif (Y' s))).map fun q => ((p.1, q.1), (p.2, q.2)))
    fun p _ => Alike.map h' (((Easy.const _).prodMk Easy.id.fst).prodMk ((Easy.const _).prodMk Easy.id.snd))
  refine .of_alike_prod (π := fun s => ((μ s).map (x s)).prod ((μ' s).map (x' s)))
    ((first.trans (second.congr (fun s => Law.ext' fun φ => ?_) fun _ => rfl)).congr
      (fun s => Law.ext' fun φ => ?_) fun s => Law.ext' fun φ => ?_)
  all_goals simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, ex_unif_pair]
  · refine (Law.ex_comm _ _ _).trans
      (Law.ex_congr _ fun ω => Eq.trans (Law.ex_congr _ fun ω' => ?_) (Law.ex_comm _ _ _))
    exact ex_unif_comp (law_add_right (g s ω')) fun u => φ ((x s ω, x' s ω'), (u, y' s ω'))
  · exact Law.ex_comm _ _ _
  · exact Law.ex_congr _ fun ω => Law.ex_comm _ _ _

variable [∀ s, Fintype (J s)] [Few J]

/-- Many independent keys on one input, each with its own leakage. -/
theorem shared (μ : ∀ s, Law (X s)) {key : ∀ s, J s → Law (K s)} {leak : ∀ s, J s → K s → Z s}
    {F : ∀ s, J s → K s → X s → Y s} (easy : ∀ (j : ∀ s, J s) (k : ∀ s, K s), Easy fun s => F s (j s) (k s))
    (h : ∀ j : ∀ s, J s, Hidden fun s => (key s (j s)).bind fun k => (μ s).map fun x =>
      ((x, leak s (j s) k), F s (j s) k x)) :
    Hidden fun s => (Law.pi (key s)).bind fun k => (μ s).map fun x =>
      ((x, fun j => leak s j (k j)), fun j => F s j (k j) x) := by
  have all := Alike.shared μ (key := key) (key' := fun s j => (key s j).prod (unif (Y s)))
    (F := fun s j k x => (leak s j k, F s j k x)) (F' := fun s j k _ => (leak s j k.1, k.2))
    (fun j k => (Easy.const _).prodMk (easy j k)) (fun _ _ => .const _) fun j =>
      (Alike.map (h j) (Easy.id.fst.fst.prodMk (Easy.id.fst.snd.prodMk Easy.id.snd))).congr (fun _ => rfl)
        fun s => Law.ext' fun φ => by
          simp only [Law.ex_bind, Law.ex_map, Law.ex_prod]
          exact Law.ex_congr _ fun k => Law.ex_comm _ _ _
  refine of_alike_prod (π := fun s => (Law.pi (key s)).bind fun k => (μ s).map fun x => (x, fun j => leak s j (k j)))
    ((all.map (f := fun s (p : X s × (J s → Z s × Y s)) => ((p.1, fun j => (p.2 j).1), fun j => (p.2 j).2))
      (.proj fun _ => by fun_prop)).congr (fun _ => rfl) fun s => Law.ext' fun φ => ?_)
  rw [Law.pi_prod, unif_fun]
  simp only [Law.ex_bind, Law.ex_map, Law.ex_prod]
  exact Law.ex_congr _ fun k => Law.ex_comm _ _ _

/-- **The triangular hybrid.** Independent pads `y j`, each pseudorandom given its own side information `x j`, remain
jointly pseudorandom when each is added to an arbitrary function of the draws of higher rank. -/
theorem triangular [∀ s, AddCommGroup (Y s)] [∀ s, LinearBits (Y s)] [Short Y] {μ : ∀ s, J s → Law (Ω s)}
    {x : ∀ s, J s → Ω s → X s} {y : ∀ s, J s → Ω s → Y s} (rank : ∀ s, J s → ℕ) (g : ∀ s, (J s → Ω s) → J s → Y s)
    (later : ∀ s j ω ω', (∀ i, rank s j < rank s i → ω i = ω' i) → g s ω j = g s ω' j)
    (h : ∀ j : ∀ s, J s, Hidden fun s => (μ s (j s)).map fun ω => (x s (j s) ω, y s (j s) ω)) :
    Hidden fun s => (Law.pi (μ s)).map fun ω => (fun j => x s j (ω j), fun j => y s j (ω j) + g s ω j) := by
  classical
  refine of_alike_prod (π := fun s => (Law.pi (μ s)).map fun ω j => x s j (ω j)) <| (Alike.hybrid rank
    (fun s U => (Law.pi (μ s)).bind fun ω => ((unif (Y s)).iid (J s)).map fun u =>
      (fun j => x s j (ω j), fun j => if j ∈ U then y s j (ω j) + g s ω j else u j)) fun j U new least => ?_).congr
    (fun s => Law.ext' fun φ => by simp [Law.ex_bind, Law.ex_map])
    fun s => Law.ext' fun φ => by simp [Law.ex_bind, Law.ex_map, Law.ex_prod, unif_fun]
  let fill (s) (ω : J s → Ω s) (u : J s → Y s) (p : X s × Y s) : (J s → X s) × (J s → Y s) :=
    (fun i => if i = j s then p.1 else x s i (ω i),
      fun i => if i = j s then p.2 + g s ω (j s) else if i ∈ U s then y s i (ω i) + g s ω i else u i)
  have easy_fill (ω : ∀ s, J s → Ω s) (u : ∀ s, J s → Y s) : Easy fun s => fill s (ω s) (u s) := by
    refine .prodMk (.pi fun i => ?_) (.pi fun i => ?_)
    · exact .cases (fun s => i s = j s) Easy.id.fst (.const _)
    · exact .cases (fun s => i s = j s) (Easy.id.snd.add (.const fun s => g s (ω s) (j s))) (.const _)
  -- the pads that are still real do not depend on the draw of least rank
  have free (s ω a i) (hi : rank s (j s) ≤ rank s i) : g s (Function.update ω (j s) a) i = g s ω i :=
    later s i _ _ fun k hk => Function.update_of_ne (by rintro rfl; omega) _ _
  refine (Alike.bind (fun s => (Law.pi (μ s)).prod ((unif (Y s)).iid (J s)))
    (f := fun s c => ((μ s (j s)).map fun ω => (x s (j s) ω, y s (j s) ω)).map (fill s c.1 c.2))
    (g := fun s c => ((((μ s (j s)).map fun ω => (x s (j s) ω, y s (j s) ω)).map Prod.fst).prod (unif (Y s))).map
      (fill s c.1 c.2))
    fun c _ => Alike.map (h j) (easy_fill _ _)).congr (fun s => Law.ext' fun φ => ?_) fun s => Law.ext' fun φ => ?_
  all_goals
    simp only [Law.ex_bind, Law.ex_map, Law.ex_prod]
    rw [Law.ex_pi_update (μ s) (j s)]
    refine Law.ex_congr _ fun ω => Eq.trans (Law.ex_congr _ fun a => ?_) (Law.ex_comm _ _ _)
  · refine Law.ex_congr _ fun u => congrArg φ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · by_cases hi : i = j s <;> simp [fill, hi]
    · by_cases hi : i = j s
      · simp [fill, hi, free s ω a (j s) le_rfl]
      · by_cases hU : i ∈ U s
        · simp [fill, hi, hU, free s ω a i (least s i hU)]
        · simp [fill, hi, hU]
  · rw [Law.ex_pi_update _ (j s)]
    refine Law.ex_congr _ fun u => (ex_unif_comp (law_add_right (g s ω (j s))) _).symm.trans <|
      Law.ex_congr _ fun v => congrArg φ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · by_cases hi : i = j s <;> simp [fill, hi]
    · by_cases hi : i = j s
      · simp [fill, hi, new s]
      · by_cases hU : i ∈ U s
        · simp [fill, hi, hU, free s ω a i (least s i hU)]
        · simp [fill, hi, hU]

end Hidden

end CipherToDecoding
