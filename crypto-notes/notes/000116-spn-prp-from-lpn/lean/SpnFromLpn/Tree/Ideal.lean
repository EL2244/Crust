import SpnFromLpn.Tree.Gates

/-!
# Truly random shuffles

A random shuffle absorbs whatever else a circuit does to the deck. It also commutes with permutations of the address,
because a random table is still a random table when it is consulted at a permuted address.
-/

noncomputable section
namespace SpnFromLpn.Decks
open Complexity Cryptography Equiv

section
variable {K H Ξ : Type} [Group K] [Finite K] [Monoid H] (q : K →* H)

/-- A uniform element of a group absorbs any other. -/
theorem map_mul_law (μ : Law K) : μ.map q * law q = law q := by
  rw [mul_eq_bind, Law.map_bind]
  refine (Law.bind_congr μ fun k => ?_).trans (Law.bind_const μ (law q))
  exact (law_congr fun l => (map_mul q k l).symm).trans (law_comp (law_mul_left k) q)

/-- Between two uniform elements of a group, `f` may be conjugated by a third. -/
theorem twirl {f : Ξ → H} {f' : Ξ → K → H} (h : ∀ ξ k, f ξ * q k = q k * f' ξ k) (μ : Law Ξ) :
    law q * μ.map f * law q = law q * μ.bind fun ξ => law (f' ξ) := by
  rw [mul_assoc, mul_eq_bind' (law q), mul_eq_bind' (law q), mul_eq_bind]
  simp only [Law.map_bind, Law.bind_bind, law_bind, law_map]
  refine Law.bind_congr _ fun ξ => Law.bind_congr _ fun k => ?_
  rw [← law_comp (law_mul_right k) fun l => q l * f' ξ k]
  simp only [h, map_mul, mul_assoc]

end

theorem commute_onWires {U V W : Type} {e : U ↪ W} {f : V ↪ W} (apart : ∀ u v, e u ≠ f v) (π σ) :
    Commute (onWires e π) (onWires f σ) := by
  have fe (u) (x) : onWires f σ x (e u) = x (e u) := onWires_of_ne (fun v => (apart u v).symm) σ x
  have ef (v) (x) : onWires e π x (f v) = x (f v) := onWires_of_ne (apart · v) π x
  refine Equiv.ext fun x => funext_inside_outside e (by simp [fe]) fun w hw => ?_
  by_cases h : ∃ v, f v = w
  · obtain ⟨v, rfl⟩ := h
    simp [ef]
  · simp [onWires_of_ne hw, onWires_of_ne (not_exists.1 h)]

variable {A : Type}

/-- The wires of the address. -/
def addressWires : A ↪ A ⊕ Fin 4 := .inl

variable [Finite A]

theorem randomShuffle_mul_self : randomShuffle A * randomShuffle A = randomShuffle A := map_mul_law _ _

theorem commute_randomShuffle (P : Law (Perm (A → F2))) : Commute (P.map (onWires addressWires)) (randomShuffle A) := by
  rw [Commute, SemiconjBy, mul_eq_bind, mul_eq_bind', Law.map_bind, Law.map_bind]
  refine Law.bind_congr _ fun π => ?_
  rw [randomShuffle, law_map, law_map, ← law_equiv (π.symm.arrowCongr (.refl Shuffle))]
  have address (x a) : onWires addressWires π x (.inl a) = π (fun a => x (.inl a)) a := onWires_apply addressWires π x a
  have deck (x j) : onWires addressWires π x (.inr j) = x (.inr j) := onWires_of_ne (fun _ => Sum.inl_ne_inr) π x
  exact law_congr fun γ => Equiv.ext fun x => funext fun w => by cases w <;> simp [address, deck]

/-- After a random shuffle, all that is left of a circuit is a permutation of the address. -/
theorem exists_addressPerm {c : KeyedCircuit (A ⊕ Fin 4)} (keeps : KeepsAddress c) :
    ∃ P : Law (Perm (A → F2)), run c * randomShuffle A = P.map (onWires addressWires) * randomShuffle A := by
  induction c with
  | nil => exact ⟨1, by rw [one_map, run_nil]⟩
  | cons g c ih =>
    obtain ⟨P, ih⟩ := ih fun g hg => keeps g (List.mem_cons_of_mem _ hg)
    obtain ⟨u, v, t | t⟩ := g
    · obtain ⟨hu, hv⟩ := keeps _ List.mem_cons_self rfl
      obtain ⟨u, rfl⟩ := Sum.isLeft_iff.1 hu
      obtain ⟨v, rfl⟩ := Sum.isLeft_iff.1 hv
      let Q := law (KeyedGate.perm ⟨u, v, t⟩)
      have gate : law (KeyedGate.perm ⟨.inl u, .inl v, .inl t⟩) = Q.map (onWires addressWires) :=
        law_congr (KeyedGate.perm_map addressWires ⟨u, v, t⟩)
      refine ⟨P * Q, ?_⟩
      rw [run_cons, gate, mul_map, mul_assoc, mul_assoc, (commute_randomShuffle Q).eq, ← mul_assoc, ih, mul_assoc]
    · choose γ hγ using perm_mem_controlled (g := ⟨u, v, .inr t⟩) rfl
      refine ⟨P, ?_⟩
      rw [← ih, run_cons, ← law_congr hγ, ← law_map, mul_assoc, randomShuffle, map_mul_law]

/-- A circuit shuffles its deck if it looks like a random shuffle followed by anything at all. -/
theorem shufflesDeck_of_indist {c : KeyedCircuit (A ⊕ Fin 4)} {S : ℕ} {ε : ℝ} {j : Law _}
    (h : run c ≈[S, ε] j * randomShuffle A) : ShufflesDeck c S (2 * ε) := by
  have again := indist_mul h.symm (.refl (randomShuffle A))
  rw [mul_assoc, randomShuffle_mul_self] at again
  exact (h.trans again).mono le_rfl (by linarith)

end SpnFromLpn.Decks
