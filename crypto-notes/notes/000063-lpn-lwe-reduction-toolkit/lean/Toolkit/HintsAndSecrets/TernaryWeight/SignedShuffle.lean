import Toolkit.HintsAndSecrets.FairBits
/-!
# A random permutation with random signs

The signed permutations take any ternary vector of weight `h` to any other, so a uniform one makes such a secret uniform.
The reduction applies it to the secret by applying it to the columns of the matrix.
-/
namespace Toolkit.TernaryWeight
noncomputable section
open Law Matrix

section
variable {R N : Type} [CommRing R] [Fintype N]

/-- `u` is `1` or `-1`. -/
def IsSign (u : R) : Prop := u = 1 ∨ u = -1

theorem IsSign.mul {u v : R} (hu : IsSign u) (hv : IsSign v) : IsSign (u * v) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [IsSign]

theorem IsSign.cancel {u : R} (hu : IsSign u) (x : R) : u * (u * x) = x := by
  rcases hu with rfl | rfl <;> simp

/-- `s` has exactly `h` nonzero entries, each `±1`. -/
def IsTernary [DecidableEq R] (h : ℕ) (s : N → R) : Prop := (∀ j, s j = 0 ∨ IsSign (s j)) ∧ hammingNorm s = h

/-- A permutation of the places, and a sign for each place. -/
def IsShuffle (π : (N → N) × (N → R)) : Prop := Function.Bijective π.1 ∧ ∀ j, IsSign (π.2 j)

omit [Fintype N] in
theorem isShuffle_id : IsShuffle ((id, fun _ => 1) : (N → N) × (N → R)) := ⟨Function.bijective_id, fun _ => .inl rfl⟩

/-- Permute the entries of `s` and give them the signs. -/
def shuffle (π : (N → N) × (N → R)) (s : N → R) : N → R := fun j => π.2 j * s (π.1 j)

variable {π : (N → N) × (N → R)} {h : ℕ} {s s' : N → R}

omit [Fintype N] in
theorem IsShuffle.injective (hπ : IsShuffle π) : Function.Injective (shuffle π) := fun s s' same => funext fun i => by
  obtain ⟨j, rfl⟩ := hπ.1.2 i
  simpa only [shuffle, (hπ.2 j).cancel] using congrArg (π.2 j * ·) (congrFun same j)

/-- A shuffle keeps inner products. -/
theorem IsShuffle.dot (hπ : IsShuffle π) (a s : N → R) : shuffle π a ⬝ᵥ shuffle π s = a ⬝ᵥ s :=
  Fintype.sum_bijective _ hπ.1 _ _ fun j =>
    ((mul_mul_mul_comm _ _ _ _).trans (mul_assoc _ _ _)).trans ((hπ.2 j).cancel _)

variable [DecidableEq R]

/-- A shuffle keeps a ternary vector ternary, with the same weight. -/
theorem IsShuffle.ternary (hπ : IsShuffle π) (hs : IsTernary h s) : IsTernary h (shuffle π s) := by
  have zero (j : N) : shuffle π s j = 0 ↔ s (π.1 j) = 0 := by rcases hπ.2 j with sign | sign <;> simp [shuffle, sign]
  refine ⟨fun j => (hs.1 (π.1 j)).imp (zero j).2 (hπ.2 j).mul, ?_⟩
  rw [← hs.2, ← hammingNorm_comp_equiv (Equiv.ofBijective _ hπ.1) s, hammingNorm_eq_sum, hammingNorm_eq_sum]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : s (π.1 j) = 0 <;> simp [zero, h]

/-- Some shuffle takes any ternary vector to any other of the same weight. -/
theorem exists_shuffle (hs : IsTernary h s) (hs' : IsTernary h s') : ∃ π, IsShuffle π ∧ shuffle π s = s' := by
  obtain ⟨place, zeros⟩ := exists_perm_of_hammingNorm_eq (hs'.2.trans hs.2.symm)
  have signs (j : N) : ∃ u, IsSign u ∧ u * s (place j) = s' j := by
    by_cases zero : s' j = 0
    · exact ⟨1, .inl rfl, by rw [(zeros j).2 zero, zero, mul_zero]⟩
    · have old := (hs.1 _).resolve_left (mt (zeros j).1 zero)
      exact ⟨s (place j) * s' j, old.mul ((hs'.1 j).resolve_left zero), by rw [mul_comm, old.cancel]⟩
  choose sign isSign right using signs
  exact ⟨(place, sign), ⟨place.bijective, isSign⟩, funext right⟩

end

variable {q n m h : ℕ} [NeZero q] [NeZero n]

theorem signedShuffle_isShuffle : ∀ π ∈ (signedShuffle q n).support, IsShuffle π := fun _ =>
  (mem_support_unif_cond (E := IsShuffle) _ isShuffle_id).1

/-- A uniform shuffle followed by a fixed one is a uniform shuffle. -/
theorem signedShuffle_then {τ : (Fin n → Fin n) × (Fin n → ZMod q)} (hτ : IsShuffle τ) :
    (signedShuffle q n).map (fun π => (π.1 ∘ τ.1, shuffle τ π.2)) = signedShuffle q n := by
  refine map_uniform_cond (E := IsShuffle) (G := IsShuffle) (Finite.injective_iff_bijective.1 fun π π' same => ?_)
    (fun π => and_congr (Function.Bijective.of_comp_iff _ hτ.1) ⟨fun signs i => ?_, fun signs j => ?_⟩)
  · exact Prod.ext (hτ.1.2.injective_comp_right (congrArg Prod.fst same)) (hτ.injective (congrArg Prod.snd same))
  · obtain ⟨j, rfl⟩ := hτ.1.2 i
    exact (hτ.2 j).cancel (π.2 (τ.1 j)) ▸ (hτ.2 j).mul (signs j)
  · exact (hτ.2 j).mul (signs _)

/-- A uniform shuffle of a ternary vector is a uniform ternary vector of the same weight. -/
theorem shuffle_uniform {s : Fin n → ZMod q} (hs : IsTernary h s) :
    (signedShuffle q n).map (shuffle · s) = ternary q n h := by
  refine map_eq_uniform_cond (E := IsTernary h) (fun π possible => (signedShuffle_isShuffle π possible).ternary hs) ?_
  intro x y hx hy
  obtain ⟨τ, hτ, rfl⟩ := exists_shuffle hx hy
  exact ⟨_, signedShuffle_then hτ, fun π image => image ▸ funext fun _ => mul_assoc _ _ _⟩

/-- Any distribution on the ternary secrets of weight `h` reduces to the uniform one. -/
theorem shuffle_secret {B : Operations} [Arith B (ZMod q)] {c : ℕ} {σ : Law (Fin n → ZMod q)}
    (hσ : ∀ s ∈ σ.support, IsTernary h s) (draw : Draws B (signedShuffle q n) c) (χ : Law (Fin m → ZMod q)) :
    Reduces B (noisy (unif _) σ χ).adv (noisy (unif _) (ternary q n h) χ).adv 1 1 (c + 1 + m * (4 * n + 1))
      fun ε => ε := by
  have uniform_matrix {π} (hπ : IsShuffle π) (F : Matrix (Fin m) (Fin n) (ZMod q) → ℝ) :
      ((unif (Matrix (Fin m) (Fin n) (ZMod q))).ex fun A => F (of fun i => shuffle π (A i))) = (unif _).ex F :=
    ex_unif_comp (law_bijective <| Finite.injective_iff_bijective.1 fun A A' same =>
      funext fun i => hπ.injective (congrFun same i)) F
  refine .of_maps (f := fun x => signedShuffle q n >>= fun π => pure (of fun i => shuffle π (x.1 i), x.2)) ?steps
    (Law.ext' fun F => ?real) (Law.ext' fun F => ?random)
  case steps =>
    refine (draw.draw.bind (Computes.pair (Computes.matrix (c := 3) fun i j => ?_) Computes.id.fst.snd)).le (by cost)
    exact Computes.mul (c := 0) (d := 2) (Computes.id.snd.snd.get (i := j))
      (Computes.lookupCell (c := 0) (d := 0) (Computes.id.fst.fst.row (i := i)) (Computes.id.snd.fst.get (i := j)))
  case real =>
    simp only [noisy_def, ex_bind', ex_pure']
    rw [ex_comm, ex_comm _ (ternary q n h)]
    refine (ex_congr_support _ fun s possible => ?_).trans (ex_const _ _)
    rw [← shuffle_uniform (hσ s possible), ex_map]
    simp only [ex_comm _ (signedShuffle q n)]
    refine ex_congr_support _ fun π drawn => ?_
    have hπ := signedShuffle_isShuffle π drawn
    have product (A : Matrix (Fin m) (Fin n) (ZMod q)) : (of fun i => shuffle π (A i)) *ᵥ shuffle π s = A *ᵥ s :=
      funext fun i => hπ.dot (A i) s
    rw [← uniform_matrix hπ fun A => χ.ex fun e => F (A, A *ᵥ shuffle π s + e)]
    simp only [product]
  case random =>
    simp only [noisy_def, ex_bind', ex_pure', ex_comm _ (signedShuffle q n)]
    refine (ex_congr_support _ fun π drawn => ?_).trans (ex_const _ _)
    exact uniform_matrix (signedShuffle_isShuffle π drawn) fun A => (unif _).ex fun b => F (A, b)

end
end Toolkit.TernaryWeight
