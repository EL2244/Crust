import Foundations.Bits.Projection
import Foundations.Prob.Triangular

/-! Tables that have two entries per index, one of them planted. -/

noncomputable section

namespace Pke

/-- The table that equals G a at each position (a, x a) and agrees with Z at all other positions. -/
def plant₂ {I P : Type} (G : I → P) (x : I → F2) (Z : I → F2 → P) : I → F2 → P :=
  fun a b => if b = x a then G a else Z a b

theorem apply_plant₂ {I P P' : Type} (f : P → P') (G : I → P) (x : I → F2) (Z : I → F2 → P) (a : I) (b : F2) :
    f (plant₂ G x Z a b) = plant₂ (fun a => f (G a)) x (fun a b => f (Z a b)) a b := apply_ite f ..

theorem plant₂_sumElim {I J P : Type} (G : I → P) (G' : J → P) (x : I → F2) (y : J → F2) (Z : I → F2 → P)
    (Z' : J → F2 → P) :
    plant₂ (Sum.elim G G') (Sum.elim x y) (Sum.elim Z Z') = Sum.elim (plant₂ G x Z) (plant₂ G' y Z') :=
  funext fun o => by cases o <;> rfl

@[fun_prop] theorem isProj_plant₂ {α C P : Type} [Finite C] [Bits α] [Bits P] {p : α → C → P} (y : C → F2)
    {Z : α → C → F2 → P} (hp : IsProj p) (hZ : IsProj Z) : IsProj fun x => plant₂ (p x) y (Z x) := by
  unfold plant₂
  fun_prop

/-- The planted table depends on its third argument only through the entries not selected by `y`. -/
theorem plant₂_idle {C P : Type} (p : C → P) (y : C → F2) (Z : C → F2 → P) :
    (plant₂ p y fun c _ => Z c (y c + 1)) = plant₂ p y Z := by
  funext c v
  by_cases h : v = y c
  · simp [plant₂, h]
  · simp [plant₂, h, F2.add_one_eq_of_ne h]

/-- Planting a uniform family in a uniform table gives a uniform table. -/
theorem law_plant₂ {I P : Type} [Finite I] [Finite P] [Nonempty P] (x : I → F2) :
    (law fun p : (I → F2 → P) × (I → P) => plant₂ p.2 x p.1) = unif (I → F2 → P) := by
  refine law_fst_of_bijective (e := fun p : (I → F2 → P) × (I → P) => (plant₂ p.2 x p.1, fun a => p.1 a (x a)))
    (Function.Involutive.bijective fun p => Prod.ext (funext₂ fun a b => ?_) (funext fun a => ?_))
  · by_cases h : b = x a <;> simp [plant₂, h]
  · simp [plant₂]

/-- Independent uniform entries at `y` and off `y` together form a uniform family of pairs. -/
theorem law_plant₂_pair {C K : Type} [Finite C] [Finite K] [Nonempty K] (y : C → F2) :
    (law fun p : (C → K) × (C → K) => plant₂ p.1 y fun c _ => p.2 c) = unif (C → F2 → K) := by
  refine law_bijective (Function.bijective_iff_has_inverse.2
    ⟨fun l => (fun c => l c (y c), fun c => l c (y c + 1)), fun p => ?_, fun l => ?_⟩)
  · simp [plant₂]
  · refine (plant₂_idle _ y l).trans (funext₂ fun c v => ?_)
    by_cases h : v = y c <;> simp [plant₂, h]

/-- Taking the entries off `y` of two uniform families of pairs gives a uniform family of pairs. -/
theorem law_idle {C P : Type} [Finite C] [Finite P] [Nonempty P] (y : C → F2) :
    (law fun (Z : F2 → C → F2 → P) c b => Z b c (y c + 1)) = unif (C → F2 → P) :=
  have idle : (law fun (Z : F2 → C → F2 → P) b c => Z b c (y c + 1)) = unif (F2 → C → P) :=
    law_pi_unif fun _ => law_pi_unif fun c => law_apply (y c + 1)
  (law_comp idle fun Y c b => Y b c).trans (law_bijective (Equiv.piComm fun _ _ => P).bijective)

/-- Suppose every shift of the entries outside x is realised by a shift of the coins that leaves everything else
unchanged. Then these entries are uniform and independent of the rest. -/
theorem law_plant₂_of_shift {Ω I P O : Type} [AddGroup Ω] [Finite Ω] [Finite I] [AddCommGroup P] [Finite P]
    {F : Ω → O} {Y : Ω → I → F2 → P} {x : I → F2} (δ : (I → P) → Ω) (hF : ∀ ω u, F (ω + δ u) = F ω)
    (hY : ∀ ω u a b, Y (ω + δ u) a b = Y ω a b + if b = x a then 0 else u a) :
    (law fun ω => (F ω, Y ω)) = law fun q : Ω × (I → F2 → P) => (F q.1, plant₂ (fun a => Y q.1 a (x a)) x q.2) := by
  let put (ω : Ω) (V : I → P) := (F ω, plant₂ (fun a => Y ω a (x a)) x fun a _ => V a)
  have other {a b} (h : ¬b = x a) : b = x a + 1 := (F2.add_one_eq_of_ne h).symm
  calc (law fun ω => (F ω, Y ω)) = law fun q : Ω × (I → P) => (F (q.1 + δ q.2), Y (q.1 + δ q.2)) := by
        rw [law_prod', funext fun u => law_comp (law_add_right (δ u)) fun ω => (F ω, Y ω), Law.bind_const]
    _ = _ := law_prod_congr fun ω => ?_
  calc _ = law fun u : I → P => put ω ((fun a => Y ω a (x a + 1)) + u) :=
        law_congr fun u => Prod.ext (hF ω u) (funext₂ fun a b => by
          by_cases h : b = x a
          · simp [put, plant₂, hY, h]
          · simp only [put, plant₂, hY, h, ite_false, Pi.add_apply, ← other h])
    _ = law fun (Z : I → F2 → P) => put ω fun a => Z a (x a + 1) :=
        (law_comp (law_add_left _) _).trans
          (law_comp (law_pi_unif fun a => law_apply (K := fun _ => P) (x a + 1)) _).symm
    _ = law fun Z => (F ω, plant₂ (fun a => Y ω a (x a)) x Z) := law_congr fun Z => Prod.ext rfl (funext₂ fun a b => by
          by_cases h : b = x a
          · simp [put, plant₂, h]
          · simp only [put, plant₂, h, ite_false, ← other h])

end Pke
