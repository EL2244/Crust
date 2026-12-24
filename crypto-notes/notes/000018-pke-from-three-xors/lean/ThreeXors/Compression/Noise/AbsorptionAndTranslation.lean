import ThreeXors.Compression.Noise.ThinnessOfNoise
import ThreeXors.Compression.NoiseSystem.CommonZerosOfSeed

/-! # Absorption and translation

Proposition 13.13. Invariance under shifts gives (Absorption), and invariance of the exchanged pair gives (Translation).
Both follow from the claim in the paper's proof: a noise vector that hides a uniform shift also hides every shift that
can be computed from the given tables (`Shifts.add`). -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Chart

open Pke.Keys

variable {X G ι : Type} [Fintype X] [Fintype G] [Fintype ι] {V : ι → Keys.Sub X} {A B : Chart X G} {g₀ : G}
  {s s' t : ℕ} {ε : ℝ}

/-- The noise vector hides a shift `z` that a circuit of size `t` computes from the given tables. Add this shift to both
sides of Definition 13.12: the side with the uniform shift keeps its distribution. -/
theorem Shifts.add (h : Shifts V A B g₀ s ε) (m₀ : Table X) {z : Tables A B → Option B.Lane → Table X}
    (circ : HasCirc z t) (mem : ∀ ω : Coins A B, z (ω.val.withFrame g₀ m₀) ∈ A.shifts B m₀)
    (hs : s' + t + 2 ^ Fintype.card X * (Fintype.card ι + 4 * Fintype.card B.Plane + 2) ≤ s) :
    (law fun p : (∀ i, V i) × Coins A B × Coins B A => view V A B g₀ m₀ p.1 p.2 0) ≈[s', 2 * ε]
      law fun p : (∀ i, V i) × Coins A B × Coins B A =>
        view V A B g₀ m₀ p.1 p.2 (z (p.2.1.val.withFrame g₀ m₀)) := by
  classical
  -- The reduction `f` adds a shift, restricted to the public set, to the noise vector that it sees.
  let W : Type := (ι → Table X) × Tables A B × (Option B.Lane → Table X)
  let f (p : W × Table X × (Option B.Lane → Table X)) : W := (p.1.1, p.1.2.1, fun o => p.1.2.2 o + p.2.1 * p.2.2 o)
  have hf : HasCirc f (Fintype.card (Option B.Lane) * (Fintype.card (X → F2) * 2)) := by
    refine ((IsProj.id.fst.fst.hasCirc (s := 0)).prodMk ((IsProj.id.fst.snd.fst.hasCirc (s := 0)).prodMk
      (HasCirc.pi_const fun o => HasCirc.pi_const fun x => ?_))).mono (by simp; rfl)
    exact (((IsProj.apply x).comp ((IsProj.apply o).comp IsProj.id.fst.snd.snd)).hasCirc (s := 0)).op (· + ·)
      (IsProj.op (· * ·) ((IsProj.apply x).comp IsProj.id.snd.fst)
        ((IsProj.apply x).comp ((IsProj.apply o).comp IsProj.id.snd.snd)))
  -- Apply it to both sides of Definition 13.12, with the shift `z` of the given tables.
  have moved := (h m₀).map (s' := s') (((hasCirc_zeros.comp_proj IsProj.id.fst).prodMk
    (circ.comp_proj IsProj.id.snd.fst)).share hf) (le_trans (le_of_eq (by simp; ring)) hs)
  have add (κ ω y) : f (view V A B g₀ m₀ κ ω y, zeros (view V A B g₀ m₀ κ ω y).1, z (view V A B g₀ m₀ κ ω y).2.1) =
      view V A B g₀ m₀ κ ω (y + z (ω.1.val.withFrame g₀ m₀)) := by
    simp only [f, view, Pi.add_apply, mul_add, add_assoc]
  simp only [law_map, add, zero_add] at moved
  -- A uniform shift plus `z` is uniform. So both views are close to the one with a uniform shift.
  have uniform := law_comp_snd
    (fun p : (∀ i, V i) × Coins A B × Coins B A => law_add_right (⟨_, mem p.2.1⟩ : A.shifts B m₀)) fun p =>
      view V A B g₀ m₀ p.1.1 p.1.2 p.2
  rw [two_mul]
  exact ((h m₀).mono (by omega) le_rfl).trans (uniform ▸ moved.symm)

omit [Fintype X] in
/-- Folding commutes with the restriction to a set of points, because a² = a. -/
private theorem fold_mul {P : Type} [Fintype P] (a : Table X) (v : Option (P × Bool) → Table X) :
    (fold fun o => a * v o) = fold v * a := funext fun x => by
  rcases F2.eq_zero_or_one (a x) with h | h <;> simp [fold, pairs, h]

/-- Folding costs two gates for each noise product, and one more, at each point. -/
private theorem hasCirc_fold {P : Type} [Fintype P] :
    HasCirc (fold : (Option (P × Bool) → Table X) → Table X) (2 ^ Fintype.card X * (2 * Fintype.card P + 1)) := by
  classical
  have entry (o x) : IsProj fun v : Option (P × Bool) → Table X => v o x := by fun_prop
  refine (HasCirc.pi_const fun x => (((entry none x).hasCirc (s := 0)).add (HasCirc.sum Finset.univ fun π _ =>
    (entry (some (π, false)) x).op (· * ·) (entry (some (π, true)) x))).congr fun v => ?_).mono (by simp [mul_comm])
  simp [fold, pairs]

/-- The claim in the proof of Proposition 13.13. On the public set, the noise looks the same if a shift that is read off
the given tables is added to the noise vector before it is folded. -/
private theorem Shifts.fold_add (h : Shifts V A B g₀ s ε)
    (hs : s' + 2 ^ Fintype.card X * (2 * Fintype.card ι + 6 * Fintype.card B.Plane + 3) ≤ s) (m₀ : Table X)
    {z : Tables A B → Option B.Lane → Table X} (proj : IsProj z)
    (mem : ∀ ω : Coins A B, z (ω.val.withFrame g₀ m₀) ∈ A.shifts B m₀) :
    (seedAtom V).Indist s' (2 * ε) (law (block A B g₀ m₀)) (law fun ω : Coins A B × Coins B A =>
      fold (N (ω.1.val.withFrame g₀ m₀) ω.2.val + z (ω.1.val.withFrame g₀ m₀))) := by
  -- The reduction `f` computes the public set and folds the noise vector.
  let f (p : (ι → Table X) × Tables A B × (Option B.Lane → Table X)) : (ι → Table X) × Table X × (Unit → Table X) :=
    (p.1, zeros p.1, fun _ => fold p.2.2)
  have hf : HasCirc f _ := (IsProj.id.fst.hasCirc (s := 0)).prodMk ((hasCirc_zeros.comp_proj IsProj.id.fst).prodMk
    (HasCirc.pi_const (f := fun p => (f p).2.2) fun _ => hasCirc_fold.comp_proj IsProj.id.snd.snd))
  -- It turns the view of a noise vector into the view of its fold on the public set.
  have e (y : Coins A B × Coins B A → Option B.Lane → Table X) :
      (law fun p : (∀ i, V i) × Coins A B × Coins B A => view V A B g₀ m₀ p.1 p.2 (y p.2)).map f =
        (seedAtom V).view ((law fun ω => fold (N (ω.1.val.withFrame g₀ m₀) ω.2.val + y ω)).map
          fun T (_ : Unit) => T) := by
    simp only [Atom.view, seedAtom, ← unifOn_pi, law_map, law_bind, f, view, fold_mul]
    exact law_prod _
  have := (h.add m₀ (proj.hasCirc (s := 0)) mem (s' := s' + _) (le_trans (le_of_eq (by simp; ring)) hs)).map hf le_rfl
  rw [e fun _ => 0, e fun ω => z (ω.1.val.withFrame g₀ m₀)] at this
  simpa only [add_zero] using! this

/-- **(Absorption)**, Proposition 13.13(a). Adding m₀f to the first component of the noise vector is a shift. -/
theorem Shifts.absorption (h : Shifts V A B g₀ s ε)
    (hs : s' + 2 ^ Fintype.card X * (2 * Fintype.card ι + 6 * Fintype.card B.Plane + 3) ≤ s)
    (m₀ : Table X) {f : Table X} (hf : f ∈ A.P) :
    (seedAtom V).Indist s' (2 * ε) (law (block A B g₀ m₀)) (law fun ω => block A B g₀ m₀ ω + m₀ * f) := by
  have := h.fold_add hs m₀ (z := fun _ o => o.elim (m₀ * f) 0) (.const _) fun _ o _ => by
    cases o
    exacts [Submodule.mem_map_of_mem hf, zero_mem _]
  convert this using 3 with ω
  simp [block, E, fold, add_right_comm]

omit [Fintype G] in
/-- Replacing the table of the frame `g₀` by a fresh uniform member of its space does not change the distribution. -/
private theorem law_withFrame [Finite G] {Ξ α : Type} [Finite Ξ] [Nonempty Ξ] {W : Keys.Sub X} (hW : W = A.M B g₀)
    (Ψ : Tables A B → Ξ → α) : (law fun p : W × Coins A B × Ξ => Ψ (p.2.1.val.withFrame g₀ p.1) p.2.2) =
      law fun p : Coins A B × Ξ => Ψ p.1.val p.2 := by
  classical
  subst hW
  rw [(isPart_update (K := fun j => A.space B j) (.inl g₀)).fst.law_eq fun p : Coins A B × Ξ => Ψ p.1.val p.2,
    law_prod']
  refine Law.bind_congr _ fun p => law_congr fun c => congrArg (Ψ · p.2) (funext fun j => ?_)
  exact (Function.apply_update (fun j (v : A.space B j) => (v : Table X)) p.1 (.inl g₀) c j).symm

open Classical in
/-- The shift of the noise vector of the exchanged pair that results from adding `ξ` to the argument. Its components are
ξ f_* and, for the factors with the frame `g₀`, ξ p_l. -/
private noncomputable def frameShift (g₀ : G) (ξ : Table X) (T' : Tables B A) (o : Option A.Lane) : Table X :=
  o.elim (ξ * T'.m g₀) fun l => if A.frame l = g₀ then ξ * T'.w l else 0

omit [Fintype X] in
/-- Adding `ξ` to the argument changes the noise vector of the exchanged pair by exactly this shift, because `g₀` is not
a helper frame. -/
private theorem N_withFrame_add (hA : A.Pointed g₀) (T : Tables A B) (T' : Tables B A) (ξ : Table X) :
    N T' (T.withFrame g₀ (T.m g₀ + ξ)) = N T' T + frameShift g₀ ξ T' := by
  classical
  have m (g) : (T.withFrame g₀ (T.m g₀ + ξ)).m g = T.m g + if g = g₀ then ξ else 0 := by
    by_cases e : g = g₀ <;> simp [Tables.withFrame, Tables.m, e]
  have other (j) : T.withFrame g₀ (T.m g₀ + ξ) (.inr j) = T (.inr j) := Function.update_of_ne (by simp) ..
  have w : (T.withFrame g₀ (T.m g₀ + ξ)).w = T.w := funext fun l => other _
  funext o
  cases o <;> simp [N, frameShift, Tables.lane, Tables.offset, m, w, other, hA.helper_ne, mul_add, add_mul,
    Finset.sum_add_distrib, mul_comm ξ, add_assoc]
  exact add_comm ..

/-- **(Translation)**, Proposition 13.13(b). With a uniform argument from S', the noise is also that of the exchanged
pair, for which adding `ξ` to the argument is a shift. -/
theorem Shifts.translation (h : Shifts V B A g₀ s ε) (hA : A.Pointed g₀)
    (hs : s' + 2 ^ Fintype.card X * (2 * Fintype.card ι + 6 * Fintype.card A.Plane + 3) ≤ s)
    {ξ : Table X} (hξ : ξ ∈ B.P) (leg : ∀ l, A.frame l = g₀ → ∀ p ∈ A.L l, ξ * p ∈ A.C l) :
    (seedAtom V).Indist s' (2 * ε) (law fun p : B.S × Coins A B × Coins B A => block A B g₀ (p.1 + ξ) p.2)
      (law fun p : B.S × Coins A B × Coins B A => block A B g₀ p.1 p.2) := by
  classical
  -- Regard the argument as a hidden table of the exchanged pair, and the table f_* as its argument.
  have exchange (Ψ : Tables A B → Tables B A → Table X) :
      (law fun p : B.S × Coins A B × Coins B A => Ψ (p.2.1.val.withFrame g₀ p.1) p.2.2.val) =
        law fun p : B.M A g₀ × Coins B A × Coins A B => Ψ p.2.2.val (p.2.1.val.withFrame g₀ p.1) := by
    rw [law_withFrame (by rw [M, hA.H_eq, sup_bot_eq]) fun T (ω : Coins B A) => Ψ T ω.val,
      law_withFrame rfl fun T' (ω : Coins A B) => Ψ ω.val T', ← law_equiv (Equiv.prodComm _ _)]
    rfl
  have left := exchange fun T T' => E (T.withFrame g₀ (T.m g₀ + ξ)) T'
  have again (T : Tables A B) (m : Table X) : (T.withFrame g₀ m).withFrame g₀ ((T.withFrame g₀ m).m g₀ + ξ) =
      T.withFrame g₀ (m + ξ) := by simp [Tables.withFrame, Tables.m]
  simp only [again] at left
  simp only [block, left, exchange E]
  -- Fix f_*.
  refine Atom.Indist.law_prod fun f => .symm ?_
  -- The shift is read off the given tables of the exchanged pair.
  have proj : IsProj (frameShift g₀ ξ : Tables B A → _) := .pi fun o => by
    cases o
    · exact .pi fun x => .const_mul _ (by fun_prop)
    · exact .ite _ (.pi fun x => .const_mul _ (by fun_prop)) (.const _)
  -- It lies in their space of shifts, so the noise hides it.
  have := h.fold_add hs f proj fun ω o _ => by
    rcases o with _ | l
    · exact ⟨ξ, hξ, by simp [frameShift, Tables.withFrame, Tables.m, mul_comm]⟩
    · simp only [frameShift, Option.elim]
      split_ifs with e
      · rw [Tables.w, Tables.withFrame, Function.update_of_ne (by simp)]
        exact leg l e _ (ω (.inr (.inr (.inr l)))).2
      · exact zero_mem _
  -- Its effect on the noise is that of adding `ξ` to the argument.
  convert this using 3 with ω ω
  · exact E_comm ..
  · rw [E_comm, E, N_withFrame_add hA]

end Pke.BiasedNoise.Chart
