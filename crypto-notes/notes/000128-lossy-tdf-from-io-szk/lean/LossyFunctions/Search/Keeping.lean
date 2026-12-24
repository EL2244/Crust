import LossyFunctions.Search.Aiming

/-!
# Regular circuits

Line (a) of Theorem 11.1. An instance that loses `j` bits is extended with bits that it ignores, until it loses as many
as a lossy key. A collision is useless if it differs only in these bits. So the useful collisions are those that a finer
table separates, one that loses `j` bits fewer, and the attacker cannot aim away from them.

On the side of the real key, the finer table keeps `j` more of the bits. The paper chooses them by a random matrix. Here
each bit in turn is moved among them, and a union bound shows that the two colliding inputs differ in none.
-/

noncomputable section
namespace LossyFunctions.Search
open Complexity Cryptography Filter Function Regime

section
variable {Y : Type} {v m ℓ a b c j : ℕ}

/-- A regular circuit loses a whole number of bits. -/
theorem exists_loss {f : Str a → Y} (h : ∃ d ≥ 2, Regular d f) : ∃ j, 0 < j ∧ j ≤ a ∧ Regular (2 ^ j) f := by
  obtain ⟨d, two, regular⟩ := h
  obtain ⟨j, le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := a) (i := d)).1
    (Dvd.intro_left _ (regular.card_range_mul.trans (by simp)))
  exact ⟨j, Nat.pos_of_ne_zero fun zero => by simp [zero] at two, le, regular⟩

theorem extends_append (f : Str a → Str b) (le : b ≤ ℓ) :
    Extends (fun w : Str v => Fin.append (fit ℓ (f (fit a w))) (bitsBetween a c w)) f c := fun _ _ =>
  append_eq_append_iff.trans (and_congr (fit_injective le).eq_iff bitsBetween_eq_iff)

/-- The paper's `(f, f')`: the extended instance, and the bits that it does not ignore. -/
theorem Extends.nestedRegular {g : Str v → Str m} {f : Str a → Y} (h : Extends g f (c + j))
    (regular : Regular (2 ^ j) f) (ac : a ≤ c) (cv : c + j ≤ v) (vm : v ≤ m) :
    NestedRegular (2 ^ (v - c)) (2 ^ (v - (c + j))) fun w => (g w, truncation (c + j) w) := by
  refine ⟨?_, regular_truncation cv (cv.trans vm), fun w w' e => ?_⟩
  · rw [show v - c = j + (v - (c + j)) by omega, pow_add]
    exact regular.extend (by omega) cv h
  · have same := (truncation_eq_iff (cv.trans vm)).1 e
    exact (h w w').2 ⟨congrArg f (fit_eq_iff.2 fun p _ => same p (by omega)), fun p _ => same p⟩

/-- Exchange position `p` with the first position that is not kept, unless it is kept itself. -/
def bringForward (c : ℕ) (p : Fin v) : Equiv.Perm (Fin v) := Equiv.swap ⟨min c p, (min_le_right _ _).trans_lt p.2⟩ p

theorem bringForward_of_lt (p : Fin v) {q : Fin v} (kept : q.val < c) : bringForward c p q = q := by
  simp only [bringForward, Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
  split_ifs <;> omega

/-- The paper's `(h, h')`: the first `c` bits, and the same with `j` others, so that bit `p` is among them. -/
def twoTruncations (m c j : ℕ) (p : Fin v) (w : Str v) : Str m × Str m :=
  (truncation c w, truncation (c + j) fun q => w (bringForward c p q))

theorem nestedRegular_twoTruncations (p : Fin v) (cv : c + j ≤ v) (vm : v ≤ m) :
    NestedRegular (2 ^ (v - c)) (2 ^ (v - (c + j))) (twoTruncations m c j p) where
  coarse := regular_truncation (by omega) (by omega)
  fine := (regular_truncation cv (cv.trans vm)).comp_perm ((bringForward c p).symm.arrowCongr (.refl F2))
  nested w w' e := (truncation_eq_iff (by omega)).2 fun q kept => by
    simpa only [bringForward_of_lt p kept] using (truncation_eq_iff (cv.trans vm)).1 e q (by omega)

/-- Two different inputs differ in some bit `p`, and the finer table for that `p` separates them. -/
theorem Collides.exists_separates {n N : ℕ} {x : Str n × Str n}
    (h : Collides (hat n ℓ N (truncation c : Str v → Str m)) x) (rows : n = ℓ + v) (room : ℓ + m ≤ N) (pos : 0 < j)
    (fits : c + j ≤ m) : ∃ p : Fin v, Separates (hats n ℓ N (twoTruncations m c j p)) x := by
  obtain ⟨p, differ⟩ := ne_iff.1 (h.of_hat rows room).1
  refine ⟨p, h.2, fun e => differ ?_⟩
  simp only [hats, twoTruncations, hat_eq_iff room, truncation_eq_iff fits] at e
  simpa only [bringForward, Equiv.swap_apply_left] using
    e.2 ⟨min c p, (min_le_right _ _).trans_lt p.2⟩ (by simp only; omega)

end

variable [Regime] [Attackers] {u ℓ s : Scale}

/-- It is hard to find a collision of a circuit of size `u` that is regular and not one-to-one. -/
abbrev RegularCollisionsHardAt (u : Scale) : Prop :=
  NoAttackerSolves u fun s (f : AnyCircuit) y => (∃ d ≥ 2, Regular d f.run) → IsCollision s f y

section
variable {n v c N : Index → ℕ} {A : ∀ i, (Str (n i) → Str (N i)) → Law (Str (n i) × Str (n i))}

/-- A hard instance gives one nested pair of tables on which the finder's collisions are almost never separated. -/
theorem Finder.exists_unseparated (hA : Finder s A) (hard : RegularCollisionsHardAt u) (uℓ : u ≤ ℓ) (le : ℓ ≤ s)
    (hN : Poly s N) (room : ∀* i, n i = ℓ i + v i ∧ u i ≤ c i ∧ c i + u i ≤ v i ∧ ℓ i + n i + 2 ≤ N i) :
    ∃ (j : Index → ℕ) (g : ∀ i, Str (v i) → Str (ℓ i + v i) × Str (ℓ i + v i)), Small s g ∧
      (∀* i, 0 < j i ∧ c i + j i ≤ v i ∧ NestedRegular (2 ^ (v i - c i)) (2 ^ (v i - (c i + j i))) (g i)) ∧
      Vanishes fun i => separated (A i) (hats (n i) (ℓ i) (N i) (g i)) := by
  have hn : Poly s n := hN.of_le (room.mono fun _ _ => by omega)
  have hv : Poly s v := hN.of_le (room.mono fun _ _ => by omega)
  have hc : Poly s c := hN.of_le (room.mono fun _ _ => by omega)
  obtain ⟨inputs, U, hinputs, hU, spec⟩ :=
    exists_evaluator (fun f => f) (by ptime) (uℓ.trans le) v (fun i => ℓ i) hv (by small)
  let extended (i a) (j : ℕ) (w : Str (v i)) := Fin.append (U i a w) (bitsBetween (inputs i a) (c i + j) w)
  obtain ⟨f, hf, fails⟩ := hA.exists_failure hard checkable_isCollision
    (fun i p => hat (n i) (ℓ i) (N i) (extended i p.1 p.2)) (fun i => answer (ℓ i) (v i) (u i))
    (by dsimp only [extended]; small) (by small)
  -- Of all the values of `j` that the reduction tries, take the number of bits that `f` loses.
  obtain ⟨j, hj⟩ := (Filter.skolem (P := fun i (j : Fin (u i + 1)) => 0 < j.val ∧ Regular (2 ^ j.val) (f i).run)).1
    (hf.mono fun i ⟨regular, short⟩ =>
      let ⟨j, pos, le, regular⟩ := exists_loss regular
      ⟨⟨j, Nat.lt_succ_of_le (le.trans (arities_le short).1)⟩, pos, regular⟩)
  have extension : ∀* i, Extends (extended i (input (u i) (f i)) (j i)) (f i).run (c i + j i) := by
    filter_upwards [hf, Scale.le_def.1 uℓ] with i ⟨_, short⟩ uℓ
    simpa only [extended, spec i _ short] using extends_append (f i).run ((arities_le short).2.trans uℓ)
  refine ⟨fun i => j i, fun i w => (extended i (input (u i) (f i)) (j i) w, truncation (c i + j i) w),
    by dsimp only [extended]; small, ?_, (fails j).mono ?_⟩
  · filter_upwards [hf, hj, room, extension] with i hf hj room extension
    have fits : c i + j i ≤ v i := by omega
    exact ⟨hj.1, fits, extension.nestedRegular hj.2 ((arities_le hf.2).1.trans room.2.1) fits (by omega)⟩
  · filter_upwards [hf, room, extension] with i hf room extension x
    simp only [Separates, hats, ne_eq, hat_eq_iff (show ℓ i + (ℓ i + v i) ≤ N i by omega)]
    exact fun ⟨⟨row, same⟩, differ⟩ =>
      isCollision_answer hf.2 (extension.collides same fun e => differ ⟨row, congrArg (fit _) e⟩)

/-- For a finder that cannot aim, the same then holds when the first table is a truncation, whichever further bits the
second one keeps. So it almost never finds a collision of the truncation. -/
theorem CannotAim.vanishes [HasGenerator] [∀ i, Nonempty (Fin (v i))] (hA : CannotAim s A)
    (hard : RegularCollisionsHardAt u) (uℓ : u ≪ ℓ) (le : ℓ ≤ s) (hN : Poly s N)
    (room : ∀* i, n i = ℓ i + v i ∧ u i ≤ c i ∧ c i + u i ≤ v i ∧ ℓ i + n i + 2 ≤ N i) :
    Vanishes fun i => success (A i) (hat (n i) (ℓ i) (N i) (truncation (c i) : Str (v i) → Str (ℓ i + v i))) := by
  obtain ⟨j, g, hg, nested, rare⟩ := hA.finder.exists_unseparated hard uℓ.le le hN room
  have hv := hg.dom.length
  have hc : Poly s c := hv.of_le (nested.mono fun _ _ => by omega)
  have hj : Poly s j := hv.of_le (nested.mono fun _ _ => by omega)
  have each (p : ∀ i, Fin (v i)) :
      Vanishes fun i => separated (A i) (hats (n i) (ℓ i) (N i) (twoTruncations (ℓ i + v i) (c i) (j i) (p i))) := by
    have moved : Small s fun i (w : Str (v i)) q => w (bringForward (c i) (p i) q) :=
      .of_isProj (fun _ => .pi fun _ => .apply _) hg.dom hg.dom
    exact rare.of_near (hA.near uℓ le hN (room.mono fun _ _ => by omega) g _ hg
      (.pair (by small) (.fit (by small) (.fit (by small) moved))) (nested.mono fun _ h => h.2.2)
      (nested.mono fun i h => nestedRegular_twoTruncations (p i) h.2.1 (Nat.le_add_left _ _)))
  refine (Vanishes.union (μ := fun i => A i (hat (n i) (ℓ i) (N i) (truncation (c i) : Str (v i) → Str (ℓ i + v i))))
    (fun i (p : Fin (v i)) => Separates (hats (n i) (ℓ i) (N i) (twoTruncations (ℓ i + v i) (c i) (j i) p)))
    (by simpa using hv.mono le_top) each).mono ?_
  filter_upwards [room, nested] with i room nested x collides
  exact collides.exists_separates room.1 (by omega) nested.1 (by omega)

end

/-- **Line (a).** If collisions of regular circuits are hard to find in the worst case, then so are those of a lossy key
that keeps at most half of the bits. -/
theorem keeping_vanishes [HasGenerator] {r n k : Scale} {P : PermutableFamily} (ur : u ≪ r) (half : ∀* i, 2 * r i ≤ n i)
    (nk : n ≪ k) (hP : P.Hides) (hard : RegularCollisionsHardAt u)
    {A : ∀ i, (Str (n i) → Str (2 * n i)) → Law (Str (n i) × Str (n i))} (hA : Finder k A) :
    Vanishes fun i => (unif _).ex fun K => success (A i) (keeping P (fun _ => r i) (n i) (k i) K) := by
  obtain ⟨ℓ, uℓ, ℓr⟩ := ur.exists_between
  have rn : r ≤ n := half.mono fun _ _ => by omega
  have room := ((Poly.le (f := fun i => 2 * ℓ i + 3) (by small) ℓr).and half).and (Scale.le_def.1 uℓ.le)
  have blind := hA.cannotAim (m := fun i => 2 * n i - 1) (hP.isPermutable (m := fun i => n i) nk (by small))
    (hP.isPermutable (m := fun i => 2 * n i) nk (by small)) nk.le (by small) (n.two_le.mono fun _ _ => by omega)
  refine (blind.vanishes (v := fun i => n i - ℓ i - 1 + 1) (c := fun i => r i - ℓ i) hard uℓ (by small) (by small)
    (room.mono fun _ _ => by omega)).congr (room.mono fun i room => ?_)
  rw [hat_truncation (by omega) (by omega), Nat.add_sub_cancel' (by omega : ℓ i ≤ r i), success_onInputs, ex_unif_pair]
  refine Law.ex_congr _ fun K => (success_disguise _ (fun _ => injective_id)
    (fun _ => (Equiv.injective _).comp (fit_injective (Nat.sub_le _ _))) _).trans ?_
  simp only [truncation, comp_apply, fit_fit (.inl (show r i ≤ 2 * n i - 1 by omega))]
  rfl

end LossyFunctions.Search
