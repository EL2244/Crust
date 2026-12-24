import SubgroupMembership.Braids.Subwords

/-!
# Dehn twists as substitutions

The punctures of a disc cut the line on which they lie into arcs, and a path is recorded by the word of the arcs that it
crosses. A round curve crosses two arcs `p` and `q` and encloses the arcs between them. Twisting about the curve makes a
path wind around it, `p q⁻¹ p q⁻¹ ⋯`, on the way to each enclosed arc.

Two facts about winding take the place of Koberda's theorem. A path that winds twice around one curve is wound around a
curve that crosses it by the twists about the latter. Twists about a disjoint curve undo at most one turn.
-/

namespace SubgroupMembership.Twist

open FreeGroup

variable {α : Type} {φ ψ : MulAut (FreeGroup α)} {p q r s : α} {inside : Set α} {n n' : ℤ} {m m' : ℕ} {g : FreeGroup α}

/-! ## Twists -/

/-- `φ` twists `n` times about the curve that crosses the arcs `p` and `q` and encloses the arcs `inside`. -/
structure IsTwist (φ : MulAut (FreeGroup α)) (p q : α) (inside : Set α) (n : ℤ) : Prop where
  ne : p ≠ q
  left : p ∉ inside
  right : q ∉ inside
  moves : ∀ k ∈ inside, φ (of k) = (of p * (of q)⁻¹) ^ n * of k * ((of p)⁻¹ * of q) ^ n
  fixes : ∀ k ∉ inside, φ (of k) = of k

namespace IsTwist

theorem swap (h : IsTwist φ p q inside n) : IsTwist φ q p inside (-n) :=
  ⟨h.ne.symm, h.right, h.left, fun k hk => by simp only [h.moves k hk, ← inv_zpow', mul_inv_rev, inv_inv], h.fixes⟩

theorem mul (h : IsTwist φ p q inside n) (h' : IsTwist ψ p q inside n') : IsTwist (φ * ψ) p q inside (n + n') := by
  refine ⟨h.ne, h.left, h.right, fun k hk => ?_, fun k hk => by simp [h.fixes k hk, h'.fixes k hk]⟩
  rw [zpow_add ((of p)⁻¹ * of q), add_comm n n', zpow_add]
  simp [h'.moves k hk, h.moves k hk, h.fixes p h.left, h.fixes q h.right, mul_assoc]

theorem inv (h : IsTwist φ p q inside n) : IsTwist φ⁻¹ p q inside (-n) := by
  refine ⟨h.ne, h.left, h.right, fun k hk => φ.injective ?_, fun k hk => φ.injective ?_⟩
  · simp [h.moves k hk, h.fixes p h.left, h.fixes q h.right, mul_assoc]
  · simp [h.fixes k hk]

theorem zpow (h : IsTwist φ p q inside 1) (n : ℤ) : IsTwist (φ ^ n) p q inside n := by
  induction n using Int.induction_on with
  | zero => simpa using h.mul h.inv
  | succ n ih => exact zpow_add_one φ n ▸ ih.mul h
  | pred n ih => exact zpow_sub_one φ (-n) ▸ ih.mul h.inv

end IsTwist

/-! ## Winding -/

/-- The word `(p q⁻¹)ᵐ`. -/
def coil (p q : α) : ℕ → List (α × Bool)
  | 0 => []
  | m + 1 => (p, true) :: (q, false) :: coil p q m

theorem coil_add (p q : α) (m m' : ℕ) : coil p q (m + m') = coil p q m ++ coil p q m' := by
  induction m with
  | zero => simp [coil]
  | succ m ih => simp [Nat.add_right_comm m 1, coil, ih]

theorem invRev_coil : invRev (coil p q m) = coil q p m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [coil_add q p, Nat.add_comm, coil_add, invRev_append, ih]; rfl

theorem mk_coil : mk (coil p q m) = (of p * (of q)⁻¹) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', ← ih]; rfl

/-- A coil between two other letters is a reduced word. -/
theorem isReduced_coil (hs : s ≠ p) (hp : p ≠ q) (hq : q ≠ r) (hr : s ≠ r) :
    IsReduced ((s, false) :: (coil p q m ++ [(r, true)])) := by
  induction m generalizing s with
  | zero => simp [coil, hr]
  | succ m ih => simp [coil, hs, hp, ih hp.symm hq]

theorem getLast?_coil : ((q, false) :: coil p q m).getLast? = some (q, false) := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [coil, List.getLast?_cons_cons] using ih

variable [DecidableEq α]

/-- Somewhere the path `g` goes `m` times around the curve that crosses the arcs `p` and `q`, in either direction. -/
def Winds (p q : α) (m : ℕ) (g : FreeGroup α) : Prop := coil p q m <:+: g.toWord ∨ coil q p m <:+: g.toWord

theorem winds_comm : Winds p q m g ↔ Winds q p m g := or_comm

theorem Winds.mono (h : Winds p q m g) (le : m' ≤ m) : Winds p q m' g := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  have shorter (p q : α) : coil p q m' <:+: coil p q (m' + d) := coil_add p q m' d ▸ (List.prefix_append ..).isInfix
  exact h.imp (shorter p q).trans (shorter q p).trans

theorem coil_infix_inv : coil p q m <:+: g.toWord → coil q p m <:+: g⁻¹.toWord
  | ⟨a, b, h⟩ => ⟨invRev b, invRev a, by simp [toWord_inv, ← h, invRev_coil]⟩

/-- It is enough to treat one direction, since the reversed path winds in the other. -/
theorem Winds.map (h : Winds r s m g) (step : ∀ g : FreeGroup α, coil r s m <:+: g.toWord → Winds p q m' (φ g)) :
    Winds p q m' (φ g) := by
  refine h.elim (step g) fun h => ?_
  simpa only [Winds, _root_.map_inv, inv_inv] using (Or.symm (step _ (coil_infix_inv h))).imp coil_infix_inv coil_infix_inv

/-! ## What a twist does to winding -/

theorem turns_mem_light (n : ℤ) : (of p * (of q)⁻¹) ^ n ∈ light p q ∧ ((of p)⁻¹ * of q) ^ n ∈ light p q :=
  ⟨zpow_mem (mul_mem left_mem_light (inv_mem right_mem_light)) n,
    zpow_mem (mul_mem (inv_mem left_mem_light) right_mem_light) n⟩

namespace IsTwist

theorem weight_le (h : IsTwist φ p q inside n) (g : FreeGroup α) : weight p q (φ g) ≤ weight p q g := by
  refine weight_map_le (fun k => ?_) g
  by_cases hk : k ∈ inside
  · exact h.moves k hk ▸ weight_light_mul_light_le (turns_mem_light n).1 (turns_mem_light n).2 _
  · rw [h.fixes k hk]

/-- A twist does not change how often a path crosses the arcs that miss the curve. -/
theorem weight_eq (h : IsTwist φ p q inside n) (g : FreeGroup α) : weight p q (φ g) = weight p q g :=
  le_antisymm (h.weight_le g) (by simpa using h.inv.weight_le (φ g))

/-- A path that enters the curve, from the arc `s` outside to the arc `r` inside, is wound around it. -/
theorem winds_of_enters (h : IsTwist φ p q inside n) (hr : r ∈ inside) (hs : s ∉ inside) (sp : s ≠ p) (sq : s ≠ q)
    (enters : [(s, false), (r, true)] <:+: g.toWord) : Winds p q n.natAbs (φ g) := by
  have positive {p q : α} {m : ℕ} (h : IsTwist φ p q inside m) (sp : s ≠ p) (sq : s ≠ q) :
      coil p q m <:+: (φ g).toWord := by
    have rp : r ≠ p := fun e => h.left (e ▸ hr)
    have rq : r ≠ q := fun e => h.right (e ▸ hr)
    refine List.IsInfix.trans (l₂ := (s, false) :: (coil p q m ++ [(r, true)])) ⟨[_], _, rfl⟩ <|
      infix_toWord_map h.weight_eq enters (one_mem _) (turns_mem_light m).2 ?_
        (isReduced_coil sp h.ne rq.symm fun e => hs (e ▸ hr)) (by simp [heavy, sp, sq]) ?_
    · show φ ((of s)⁻¹ * of r) = 1 * ((of s)⁻¹ * (FreeGroup.mk (coil p q m) * of r)) * _
      simp [mk_coil, h.moves r hr, h.fixes s hs, mul_assoc]
    · rw [← List.cons_append, List.getLast?_concat]
      simp [heavy, rp, rq]
  rcases n.natAbs_eq with eq | eq
  · exact .inl (positive (eq ▸ h) sp sq)
  · exact .inr (positive ((show -n = n.natAbs by omega) ▸ h.swap) sq sp)

/-- **Crossing curves.** A path that winds twice around a curve that crosses ours enters ours. -/
theorem winds_of_crossing (h : IsTwist φ p q inside n) (hr : r ∈ inside) (hs : s ∉ inside) (sp : s ≠ p) (sq : s ≠ q)
    (winds : Winds r s 2 g) : Winds p q n.natAbs (φ g) :=
  winds.map fun _ subword => h.winds_of_enters hr hs sp sq (.trans ⟨[(r, true)], [(s, false)], rfl⟩ subword)

/-- **Disjoint curves** through a common arc. Twists about one undo at most one turn around the other. -/
theorem winds_of_disjoint (h : IsTwist φ p q inside n) (sp : s ≠ p) (sq : s ≠ q) (winds : Winds p s (m + 1) g) :
    Winds p s m (φ g) := by
  -- the subword from the first crossing of `s` to the last is kept
  obtain ⟨u, hu, v, hv, image⟩ : ∃ u ∈ light p q, ∃ v ∈ light p q,
      φ (FreeGroup.mk ((s, false) :: coil p s m)) = u * FreeGroup.mk ((s, false) :: coil p s m) * v := by
    rw [mk_cons, mk_coil, _root_.map_mul, map_pow]
    by_cases hs : s ∈ inside
    · have slide : of p * (((of p)⁻¹ * of q) ^ n)⁻¹ = (of p * (of q)⁻¹) ^ n * of p :=
        inv_zpow ((of p)⁻¹ * of q) n ▸ SemiconjBy.zpow_right (by simp [SemiconjBy, mul_assoc]) n
      have turn : φ (of p * (of s)⁻¹) = (of p * (of q)⁻¹) ^ n * (of p * (of s)⁻¹) * ((of p * (of q)⁻¹) ^ n)⁻¹ := by
        simp [h.moves s hs, h.fixes p h.left, ← mul_assoc, slide]
      refine ⟨_, inv_mem (turns_mem_light n).2, _, inv_mem (turns_mem_light n).1, ?_⟩
      rw [turn, conj_pow]
      simp [h.moves s hs, mul_assoc]
    · exact ⟨1, one_mem _, 1, one_mem _, by simp [h.fixes s hs, h.fixes p h.left]⟩
  refine winds.map fun g subword => .inl ?_
  have subword := (List.suffix_cons (p, true) ((s, false) :: coil p s m)).isInfix.trans subword
  exact (List.suffix_cons ..).isInfix.trans <| infix_toWord_map h.weight_eq subword hu hv image
    (List.IsChain.infix isReduced_toWord subword) (by simp [heavy, sp, sq]) (by simp [getLast?_coil, heavy, sp, sq])

end IsTwist

end SubgroupMembership.Twist
