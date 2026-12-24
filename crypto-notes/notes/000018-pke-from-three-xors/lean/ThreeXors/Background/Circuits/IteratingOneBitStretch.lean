import ThreeXors.Background.Circuits.GeneratorWithPublicCoins

/-! # Stretching a generator that has public coins

A form of Lemma 12.27. A generator that stretches l bits by one bit is iterated j times, with fresh public coins each
time. This gives j pseudorandom bits, and the size and the advantage grow by a factor j (`gen_of_one_bit_stretch`). -/

open scoped Classical

namespace LongLabels
open Pke

/-- From 2l bits, the first l as the next key and the bit after them as an output. This turns a generator that doubles
the length into one that stretches by one bit. -/
def stateAndBit {l : ℕ} (h : 0 < l) (y : V (2 * l)) : V l × F2 := (fun i => y ⟨i.1, by omega⟩, y ⟨l, by omega⟩)

theorem isProj_stateAndBit {l : ℕ} (h : 0 < l) : IsProj (stateAndBit h) :=
  IsProj.prodMk (IsProj.pi fun _ => IsProj.apply _) (IsProj.apply _)

/-- The first l + 1 bits of a uniform string are uniform. -/
theorem law_stateAndBit {l : ℕ} (h : 0 < l) : law (stateAndBit h) = unif (V l × F2) := by
  refine law_of_surjective (AddMonoidHom.mk' (stateAndBit h) fun _ _ => rfl) fun p => ?_
  refine ⟨fun j => if k : j.1 < l then p.1 ⟨j.1, k⟩ else p.2, Prod.ext (funext fun i => ?_) ?_⟩
  · exact dite_eq_left i.2
  · exact dite_eq_right (Nat.lt_irrefl l)

/-- Iterating the generator X gives j output bits. The proof replaces the first value of X by a uniform string, after
which the next key is uniform and the induction applies. -/
theorem gen_of_one_bit_stretch {l T s : ℕ} {ε : ℝ} {W : Type} [Bits W] [Finite W] [Nonempty W] {X : W × V l → V l × F2}
    (w : len W ≤ T) (x : HasCirc X T) (i : (law fun ω : W × V l => (ω.1, X ω)) ≈[s, ε] unif (W × V l × F2)) {s' : ℕ} :
    ∀ j, s' + j * T ≤ s → Gen l j (j * T) s' (j * ε)
  | 0, _ => by
    -- With no output there is nothing to distinguish.
    refine ⟨Unit, inferInstance, inferInstance, inferInstance, fun _ => 0, by simp, (IsProj.const _).hasCirc, ?_⟩
    have : (law fun ω : Unit × V l => (ω.1, (0 : V 0))) = unif (Unit × V 0) := by
      rw [← law_id (Ω := Unit × V 0), law_congr (Y := fun _ => (((), 0) : Unit × V 0)) fun _ => rfl,
        law_congr (X := fun ω : Unit × V 0 => ω) (Y := fun _ => (((), 0) : Unit × V 0)) fun _ => Subsingleton.elim _ _,
        law_const, law_const]
    simpa using Indist.of_eq this
  | j + 1, hs => by
    rw [Nat.add_mul, one_mul] at hs
    -- Let Y be the generator for j bits, with its public coins in U.
    obtain ⟨U, _, _, _, Y, u, y, k⟩ := gen_of_one_bit_stretch w x i (s' := s') j (by omega)
    -- From a value of X, the map F outputs the extra bit and runs Y on the new key.
    let F (c : U) (q : W × V l × F2) : (W × U) × V (j + 1) := ((q.1, c), Fin.cons q.2.2 (Y (c, q.2.1)))
    have cF (c : U) : HasCirc (F c) (j * T) := by
      have a : HasCirc (fun q : W × V l × F2 => (q, Y (c, q.2.1))) (0 + j * T) :=
        (IsProj.id.hasCirc (s := 0)).prodMk (y.comp_proj (by fun_prop))
      have b : IsProj fun z : (W × V l × F2) × V j => (((z.1.1, c), Fin.cons z.1.2.2 z.2) : (W × U) × V (j + 1)) :=
        IsProj.prodMk (by fun_prop) (IsProj.cons (by fun_prop) (by fun_prop))
      exact (b.comp_circ a).mono (by omega)
    refine ⟨W × U, inferInstance, inferInstance, inferInstance,
      fun p => Fin.cons (X (p.1.1, p.2)).2 (Y (p.1.2, (X (p.1.1, p.2)).1)),
      by rw [len_prod, Nat.add_mul]; omega, ?_, ?_⟩
    -- The circuit is one copy of X and one of Y.
    · have a : HasCirc (fun p : (W × U) × V l => X (p.1.1, p.2)) T := x.comp_proj (by fun_prop)
      have b : HasCirc (fun z : ((W × U) × V l) × (V l × F2) => (z, Y (z.1.1.2, z.2.1))) (0 + j * T) :=
        (IsProj.id.hasCirc (s := 0)).prodMk (y.comp_proj (by fun_prop))
      have c : IsProj fun z : (((W × U) × V l) × (V l × F2)) × V j => (Fin.cons z.1.2.2 z.2 : V (j + 1)) :=
        IsProj.cons (by fun_prop) (by fun_prop)
      exact (HasCirc.share a (c.comp_circ b)).mono (by rw [Nat.add_mul]; omega)
    -- For security, first replace the value of X by a uniform string.
    · have h1 : (law fun p : U × W × V l => F p.1 (p.2.1, X p.2)) ≈[s', ε] law fun p : U × W × V l × F2 => F p.1 p.2 :=
        Indist.law_prod fun c => i.map (cF c) (by omega)
      -- The new key is then uniform, so the output of Y can be replaced as well.
      let G (a : W × F2) (q : U × V j) : (W × U) × V (j + 1) := ((a.1, q.1), Fin.cons a.2 q.2)
      have h2 : (law fun p : (W × F2) × U × V l => G p.1 (p.2.1, Y p.2)) ≈[s', j * ε]
          law fun p : (W × F2) × U × V j => G p.1 p.2 :=
        Indist.law_prod fun a => k.map_proj (f := G a)
          (IsProj.prodMk (by fun_prop) (IsProj.cons (by fun_prop) (by fun_prop)))
      -- It remains to regroup the coins, at the two ends and between the two steps.
      have e0 : (law fun ω : (W × U) × V l =>
            (ω.1, (Fin.cons (X (ω.1.1, ω.2)).2 (Y (ω.1.2, (X (ω.1.1, ω.2)).1)) : V (j + 1)))) =
          law fun p : U × W × V l => F p.1 (p.2.1, X p.2) :=
        (law_equiv (⟨fun p => ((p.2.1, p.1), p.2.2), fun ω => (ω.1.2, ω.1.1, ω.2), fun _ => rfl, fun _ => rfl⟩ :
          U × W × V l ≃ (W × U) × V l) _).symm
      have e1 : (law fun p : U × W × V l × F2 => F p.1 p.2) = law fun p : (W × F2) × U × V l => G p.1 (p.2.1, Y p.2) :=
        (law_equiv (⟨fun p => (p.2.1, p.1.1, p.2.2, p.1.2), fun q => ((q.2.1, q.2.2.2), q.1, q.2.2.1),
          fun _ => rfl, fun _ => rfl⟩ : (W × F2) × U × V l ≃ U × W × V l × F2) _).symm
      have e2 : (law fun p : (W × F2) × U × V j => G p.1 p.2) = unif ((W × U) × V (j + 1)) :=
        law_bijective (Equiv.bijective (⟨fun p => G p.1 p.2, fun z => ((z.1.1, z.2 0), z.1.2, Fin.tail z.2),
          fun _ => rfl, fun z => Prod.ext rfl (Fin.cons_self_tail z.2)⟩ : (W × F2) × U × V j ≃ (W × U) × V (j + 1)))
      rw [e0, ← e2]
      rw [e1] at h1
      exact (h1.trans h2).mono le_rfl (by push_cast; linarith)

end LongLabels
