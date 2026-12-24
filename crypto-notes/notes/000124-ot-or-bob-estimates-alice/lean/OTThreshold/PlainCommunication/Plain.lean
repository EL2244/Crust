import OTThreshold.Background.Executions
import OTThreshold.Background.Sources

/-! # All correlation passes through the transcript

Given the transcript, the two views of a protocol are independent. This file isolates that property, and shows that nothing
the parties do can destroy it. -/

noncomputable section
namespace OTThreshold

variable {A B A' B' M X Y X' Y' : Type} {μ : Law (A × B)}

/-- The two views are independent given a value `z` that each of them determines. They can be drawn by first drawing `z` from
`ζ` and then drawing from `a z` and `b z`, and each party finds `z` again by `zA` or `zB`. -/
def IsPlain (μ : Law (A × B)) : Prop :=
  ∃ (Z : Type) (ζ : Law Z) (a : Z → Law A) (b : Z → Law B) (zA : A → Z) (zB : B → Z), ∀ φ : Z → A → Z → B → ℝ,
    (μ.ex fun v => φ (zA v.1) v.1 (zB v.2) v.2) = ζ.ex fun z => (a z).ex fun x => (b z).ex fun y => φ z x z y

/-- A public value, followed by private draws. -/
theorem isPlain_public {Z : Type} (ζ : Law Z) (a : Z → Law A) (b : Z → Law B) :
    IsPlain (ζ.bind fun z => (a z).bind fun x => (b z).map fun y => ((z, x), (z, y))) :=
  ⟨Z, ζ, fun z => (a z).map (z, ·), fun z => (b z).map (z, ·), Prod.fst, Prod.fst, fun _ => rfl⟩

theorem isPlain_prod (a : Law A) (b : Law B) : IsPlain (a.prod b) :=
  ⟨Unit, .pure (), fun _ => a, fun _ => b, fun _ => (), fun _ => (), fun _ => rfl⟩

namespace IsPlain

theorem swap (h : IsPlain μ) : IsPlain (μ.map Prod.swap) := by
  obtain ⟨Z, ζ, a, b, zA, zB, h⟩ := h
  exact ⟨Z, ζ, b, a, zB, zA, fun φ => (h fun z x z' y => φ z' y z x).trans (ζ.ex_congr fun _ => Law.ex_comm ..)⟩

/-- The views may be written in another way. -/
theorem recode (h : IsPlain μ) {f : A → A'} {g : B → B'} (hf : f.Injective) (hg : g.Injective) :
    IsPlain (μ.map fun v => (f v.1, g v.2)) := by
  obtain ⟨Z, ζ, a, b, zA, zB, h⟩ := h
  have := μ.nonempty.map Prod.fst
  have := μ.nonempty.map Prod.snd
  obtain ⟨f', hf'⟩ := hf.hasLeftInverse
  obtain ⟨g', hg'⟩ := hg.hasLeftInverse
  refine ⟨Z, ζ, fun z => (a z).map f, fun z => (b z).map g, fun x => zA (f' x), fun y => zB (g' y), fun φ => ?_⟩
  simpa only [Law.ex_map, hf' _, hg' _] using h fun z x z' y => φ z (f x) z' (g y)

theorem prod {ν : Law (A' × B')} (h : IsPlain μ) (h' : IsPlain ν) :
    IsPlain ((μ.prod ν).map fun v => ((v.1.1, v.2.1), (v.1.2, v.2.2))) := by
  obtain ⟨Z, ζ, a, b, zA, zB, h⟩ := h
  obtain ⟨Z', ζ', a', b', zA', zB', h'⟩ := h'
  refine ⟨Z × Z', ζ.prod ζ', fun z => (a z.1).prod (a' z.2), fun z => (b z.1).prod (b' z.2),
    fun x => (zA x.1, zA' x.2), fun y => (zB y.1, zB' y.2), fun φ => ?_⟩
  refine (h fun z x w y => ν.ex fun v => φ (z, zA' v.1) (x, v.1) (w, zB' v.2) (y, v.2)).trans (ζ.ex_congr fun z => ?_)
  simp only [fun x y => h' fun z' x' w' y' => φ (z, z') (x, x') (z, w') (y, y'), Law.ex_map, Law.ex_prod]
  simp only [Law.ex_comm _ ζ', Law.ex_comm (b z) (a' _)]

theorem iid (h : IsPlain μ) (ι : Type) [Finite ι] :
    IsPlain ((μ.iid ι).map fun v => (fun i => (v i).1, fun i => (v i).2)) := by
  obtain ⟨Z, ζ, a, b, zA, zB, h⟩ := h
  refine ⟨ι → Z, ζ.iid ι, fun z => .pi fun i => a (z i), fun z => .pi fun i => b (z i), fun x i => zA (x i),
    fun y i => zB (y i), fun φ => ?_⟩
  have one : (μ.map fun v => ((zA v.1, v.1), (zB v.2, v.2))) =
      ζ.bind fun z => (a z).bind fun x => (b z).map fun y => ((z, x), (z, y)) :=
    Law.ext' fun ψ => h fun z x z' y => ψ ((z, x), (z', y))
  have all := congrArg (fun ν : Law ((Z × A) × Z × B) => (ν.iid ι).ex fun w =>
    φ (fun i => (w i).1.1) (fun i => (w i).1.2) (fun i => (w i).2.1) fun i => (w i).2.2) one
  simpa only [Law.iid, Law.pi_map, Law.pi_bind, Law.ex_map, Law.ex_bind] using all

/-- Alice sends a message. Conditioning on it changes the law of her view and leaves Bob's alone. -/
theorem aliceSends (h : IsPlain μ) (f : A → M) : IsPlain (μ.map fun v => ((v.1, f v.1), (v.2, f v.1))) := by
  obtain ⟨Z, ζ, a, b, zA, zB, h⟩ := h
  refine ⟨Z × M, ζ.bind fun z => ((a z).map f).map (z, ·), fun z => ((a z.1).cond (f · = z.2)).map (·, z.2),
    fun z => (b z.1).map (·, z.2), fun x => (zA x.1, x.2), fun y => (zB y.1, y.2), fun φ => ?_⟩
  exact (h fun z x z' y => φ (z, f x) (x, f x) (z', f x) (y, f x)).trans <| ζ.ex_congr fun z =>
    ((a z).ex_ex_cond f fun m x => (b z).ex fun y => φ (z, m) (x, m) (z, m) (y, m)).symm

theorem bobSends (h : IsPlain μ) (g : B → M) : IsPlain (μ.map fun v => ((v.1, g v.2), (v.2, g v.2))) :=
  (h.swap.aliceSends g).swap

/-- The parties go on to run any protocol, on inputs taken from their views. -/
theorem andThen (h : IsPlain μ) (π : ProtocolWithInputs A' B' X Y) (x : A → A') (y : B → B') :
    IsPlain (μ.bind fun v => (π.views (x v.1) (y v.2)).map fun u => ((v.1, u.1), (v.2, u.2))) := by
  suffices all : ∀ k, IsPlain ((μ.prod ((randomTape π.coins).prod (randomTape π.coins))).map fun w =>
      let t := π.history (x w.1.1) (y w.1.2) w.2.1 w.2.2 k
      ((w.1.1, View.mk (x w.1.1) w.2.1 t), (w.1.2, View.mk (y w.1.2) w.2.2 t))) from all π.rounds
  have starts {C I : Type} (input : C → I) : (fun p : C × Tape => (p.1, View.mk (input p.1) p.2 [])).Injective := by
    rintro ⟨⟩ ⟨⟩ same
    simp_all
  have hears {C I : Type} : (fun p : (C × View I) × Message =>
      (p.1.1, View.mk p.1.2.input p.1.2.tape (p.1.2.messages ++ [p.2]))).Injective := by
    rintro ⟨⟨_, ⟨⟩⟩, _⟩ ⟨⟨_, ⟨⟩⟩, _⟩ same
    simp_all
  intro k
  induction k with
  | zero => exact (h.prod (isPlain_prod _ _)).recode (starts x) (starts y)
  | succ k ih =>
    by_cases turn : k % 2 = 0
    · simp only [π.history_succ, ite_eq_left turn]
      exact (ih.aliceSends fun v => π.sayA v.2).recode hears hears
    · simp only [π.history_succ, ite_eq_right turn]
      exact (ih.bobSends fun v => π.sayB v.2).recode hears hears

theorem onSamples {S : Source X Y} (h : IsPlain S.views) (π : ProtocolWithInputs (List X) (List Y) X' Y') (N : ℕ) :
    IsPlain (π.onSamples N S).views :=
  (h.iid (Fin N)).andThen π (fun v => .ofFn fun i => S.outA (v i)) fun v => .ofFn fun i => S.outB (v i)

theorem bothWays {S : Source X Y} (h : IsPlain S.views) : IsPlain S.bothWays.views := h.prod h.swap

end IsPlain

theorem isPlain_source (π : Protocol X Y) : IsPlain π.source.views :=
  ((isPlain_prod (.pure ()) (.pure ())).andThen π id id).recode Prod.snd_injective Prod.snd_injective

end OTThreshold
