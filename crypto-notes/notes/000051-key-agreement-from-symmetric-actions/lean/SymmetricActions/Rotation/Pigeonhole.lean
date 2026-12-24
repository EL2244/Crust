import SymmetricActions.Calculus.Counting
import SymmetricActions.Rotation.Arrows

/-! # Among more than `n` symmetries, two agree on a given point

There are `r` levels, each with `w + 1` slots, and each slot offers at least one symmetry. Those at level `i` hold a set `E i`
still, and these sets grow. Of the `(w + 1) ^ r > n` products, two send the point `v` to the same place. If they first differ
at level `i`, their quotient holds both `E i` and `v` still. This is the count in Lemma 10.9, which includes Step 1 of
Lemma 10.6. -/

noncomputable section
namespace SymmetricActions
open Equiv Complexity Formula

variable {α : Type} {e : α → Tree} {n w j : α → ℕ} {F D : ∀ a, Finset (Fin (n a))} {v : ∀ a, Fin (n a)}
  {Γ Ψ Ψ' : ∀ a, Formula (n a)} {P : ∀ a, Claim (n a) → Prop} {H H' : ∀ a, Finset (Perm (Fin (n a)))}

variable (e F v Γ) in
/-- Given any symmetry `⟨γ; π⟩` with `P π`, the symmetries `⟨γ h; π⟩` with `h ∈ H` send `v` to at least `j` places, or else `Ψ`
holds (the formula (10.6)). -/
def Spreads (P : ∀ a, Claim (n a) → Prop) (j : α → ℕ) (H : ∀ a, Finset (Perm (Fin (n a)))) (Ψ : ∀ a, Formula (n a)) : Prop :=
  Derives (ext e fun a => {γ // γ ∈ inside (F a)} × {π // P a π}) (fun p => Γ p.1 ⋏ arrow (F p.1) p.2.1.1 p.2.2.1) fun p =>
    atLeast (j p.1) (fun q => ⋁ h : H p.1, arrow (F p.1) (p.2.1.1 * h.1) (insert (v p.1, q) p.2.2.1)) (Ψ p.1)

theorem Spreads.apply {α' : Type} {e' : α' → Tree} (h : Spreads e F v Γ P j H Ψ) (φ : α' → α) (hφ : PTree e' fun a => e (φ a))
    (γ : ∀ a, Perm (Fin (n (φ a)))) (π : ∀ a, Claim (n (φ a))) (small : ∀ a, γ a ∈ inside (F (φ a))) (allowed : ∀ a, P (φ a) (π a))
    (hγ : PTime e' γ := by writable) (hπ : PTime e' π := by writable) :
    Derives e' (fun a => Γ (φ a) ⋏ arrow (F (φ a)) (γ a) (π a)) fun a =>
      atLeast (j (φ a)) (fun q => ⋁ h : H (φ a), arrow (F (φ a)) (γ a * h.1) (insert (v (φ a), q) (π a))) (Ψ (φ a)) :=
  Derives.pull h (fun a => ⟨φ a, ⟨γ a, small a⟩, π a, allowed a⟩) (hφ.node (PTree.node hγ hπ))

variable (hn : PTime e n) (hF : PTime e F) (hv : PTime e v) (hΓ : PTime e Γ)
include hn hF hv hΓ

/-- The point has at least one image. -/
theorem spreads_one (hH : PTime e H) (hΨ : PTime e Ψ) (one : ∀ a, 1 ∈ H a) : Spreads e F v Γ P (fun _ => 1) H Ψ := by
  have known : Derives (ext e fun a => {γ // γ ∈ inside (F a)} × {π // P a π}) (fun p => Γ p.1 ⋏ arrow (F p.1) p.2.1.1 p.2.2.1)
    fun p => arrow (F p.1) p.2.1.1 p.2.2.1 := .entails fun _ => .right
  exact (known.extend hn.weaken hv.weaken).weaken fun p =>
    .trans (.cases fun q => .any q (.any ⟨1, one _⟩ .rfl)) .atLeast_one

/-- We may assume that the images of a few more points are known. -/
theorem Spreads.of_total (h : Spreads e F v Γ (fun a π => π.image Prod.fst = D a) j H Ψ) (few : Few e D) (hj : PTime e j)
    (hH : PTime e H) (hΨ : PTime e Ψ) (sub : ∀ a π, P a π → π.image Prod.fst ⊆ D a) : Spreads e F v Γ P j H Ψ := by
  obtain ⟨X, hX, total, split⟩ := (few.pull Sigma.fst (ptree_ext (ι := fun a => {γ // γ ∈ inside (F a)} × {π // P a π}))).exists_images
    (g := fun p => p.2.1.1) (π := fun p => p.2.2.1) hn.weaken hF.weaken (by writable) (by writable)
  refine Derives.cases (split.strengthen fun _ => .right) (by writable) (by writable) ?_
  have each := h.apply (e' := ext (ext e fun a => {γ // γ ∈ inside (F a)} × {π // P a π}) fun p => X p) (fun p => p.1.1)
    PTree.self.fst.fst (fun p => p.1.2.1.1) (fun p => p.2.1) (fun p => p.1.2.1.2)
    fun p => (total _ _ p.2.2).2.trans (Finset.union_eq_right.2 (sub _ _ p.1.2.2.2))
  exact .strengthen (each.give each fun p => .atLeast (fun _ => .cases fun h => .any h
    (.restrict (Finset.insert_subset_insert _ (total _ _ p.2.2).1))) .rfl) fun _ => .and (Entails.left.trans .left) .right

variable {r : ℕ} {κ : α → Type} [∀ a, Fintype (κ a)] [∀ a, Coded (κ a)] {place : ∀ a, κ a → Fin r × Fin (w a + 1)}
  {g : ∀ a, κ a → Perm (Fin (n a))} {Φ : ∀ a, κ a → Formula (n a)} (hw : PTime e w) (hplace : PTime e place) (hg : PTime e g)
  (hΦ : PTime e Φ) (small : ∀ a o, g a o ∈ inside (F a)) (offer : ∀ a x, Entails (Γ a) (⋁ o : {o // place a o = x}, Φ a o.1))
include hw hplace hg hΦ small

variable (F v place g Φ H) in
/-- Some symmetry `⟨γ g h; π⟩`, with `g` an option at the place `x` and `h ∈ H`, sends `v` to `q`. -/
def sendsTo (a : α) (γ : Perm (Fin (n a))) (π : Claim (n a)) (x : Fin r × Fin (w a + 1)) (q : Fin (n a)) : Formula (n a) :=
  ⋁ y : {o // place a o = x} × H a, Φ a y.1.1 ⋏ arrow (F a) (γ * (g a y.1.1 * y.2.1)) (insert (v a, q) π)

omit hn hΓ hw in
/-- If two slots give the same image, then a quotient holds `v` still. -/
theorem sendsTo_meet (i : Fin r) (hH : PTime e H) (hΨ : PTime e Ψ) (later : ∀ a, ∀ h ∈ H a, h ∈ inside (F a))
    (collide : ∀ a o o', (place a o).1 = i → (place a o').1 = i → place a o' ≠ place a o → ∀ h ∈ H a, ∀ h' ∈ H a,
      Entails (Φ a o ⋏ arrow (F a) ((g a o' * h')⁻¹ * (g a o * h)) (still (insert (v a) (D a)))) (Ψ a)) :
    Derives (ext (ext e fun a => {γ // γ ∈ inside (F a)} × {π : Claim (n a) // π.image Prod.fst = D a})
        fun p => {x : Fin (w p.1 + 1) × Fin (w p.1 + 1) × Fin (n p.1) // x.1 ≠ x.2.1})
      (fun p => sendsTo F v H place g Φ p.1.1 p.1.2.1.1 p.1.2.2.1 (i, p.2.1.1) p.2.1.2.2 ⋏
        sendsTo F v H place g Φ p.1.1 p.1.2.1.1 p.1.2.2.1 (i, p.2.1.2.1) p.2.1.2.2) fun p => Ψ p.1.1 := by
  have hκ := hg.listed
  unfold sendsTo
  refine .pairs (by writable) (by writable) hΨ.weaken.weaken ?_
  exact .weaken (.collision (by writable) (by writable) (by writable) (by writable) (by writable) (by writable) (by writable)
      (fun p => (Finset.image_insert ..).trans (congrArg (insert (v p.1.1.1)) p.1.1.2.2.2))
      (fun p => mul_mem p.1.1.2.1.2 (mul_mem (small _ _) (later _ _ p.2.1.2.2)))
      fun p => mul_mem p.1.1.2.1.2 (mul_mem (small _ _) (later _ _ p.2.2.2.2)))
    (fun p => collide p.1.1.1 p.2.1.1.1 p.2.2.1.1 (congrArg Prod.fst p.2.1.1.2) (congrArg Prod.fst p.2.2.1.2)
      (fun eq => p.1.2.2 (congrArg Prod.snd (p.2.1.1.2.symm.trans (eq.symm.trans p.2.2.1.2)) :)) _ p.2.1.2.2 _ p.2.2.2.2)
    hΨ.weaken.weaken.weaken

include offer

/-- Each slot gives as many images as the later levels do. -/
theorem Spreads.slot (h : Spreads e F v Γ P j H Ψ) (i : Fin r) (hD : PTime e D) (hj : PTime e j) (hH : PTime e H)
    (hΨ' : PTime e Ψ') (allowed : ∀ a (π : Claim (n a)), π.image Prod.fst = D a → P a π)
    (holds : ∀ a o, (place a o).1 = i → Entails (Φ a o) (arrow (F a) (g a o) (still (D a)))) (keep : ∀ a, Entails (Ψ a) (Ψ' a)) :
    Derives (ext (ext e fun a => {γ // γ ∈ inside (F a)} × {π : Claim (n a) // π.image Prod.fst = D a}) fun p => Fin (w p.1 + 1))
      (fun p => Γ p.1.1 ⋏ arrow (F p.1.1) p.1.2.1.1 p.1.2.2.1) fun p =>
        atLeast (j p.1.1) (sendsTo F v H place g Φ p.1.1 p.1.2.1.1 p.1.2.2.1 (i, p.2)) (Ψ' p.1.1) := by
  have hκ := hg.listed
  unfold sendsTo
  refine .cases (.entails fun p => Entails.left.trans (offer p.1.1 (i, p.2))) (by writable) (by writable) ?_
  have next := h.apply (e' := ext (ext (ext e fun a => {γ // γ ∈ inside (F a)} × {π : Claim (n a) // π.image Prod.fst = D a})
      fun p => Fin (w p.1 + 1)) fun p => {o // place p.1.1 o = (i, p.2)})
    (fun p => p.1.1.1) PTree.self.fst.fst.fst (fun p => p.1.1.2.1.1 * g p.1.1.1 p.2.1) (fun p => p.1.1.2.2.1)
    (fun p => mul_mem p.1.1.2.1.2 (small _ _)) fun p => allowed _ _ p.1.1.2.2.2
  refine .give (.entails fun _ => .right) (.trans (.and (.entails fun _ => Entails.left.trans .left) ?_) next)
    fun p => .atLeast (fun _ => .cases fun h => .any (p.2, h) .both) (keep _)
  exact .mul (.entails fun _ => Entails.left.trans .right)
    (.entails fun p => Entails.right.trans (holds _ _ (congrArg Prod.fst p.2.2))) (fun _ => small _ _)
    fun p x y mem => ⟨x, Finset.mem_diag.2 ⟨p.1.1.2.2.2.le (Finset.mem_image.2 ⟨(x, y), mem, rfl⟩), rfl⟩, mem⟩

/-- One level multiplies the number of images by the number of slots, unless two slots give a common image. -/
theorem Spreads.level (h : Spreads e F v Γ P j H Ψ) (i : Fin r) (hD : PTime e D) (hj : PTime e j) (hH : PTime e H)
    (hH' : PTime e H') (hΨ' : PTime e Ψ') (pos : ∀ a, 0 < j a) (allowed : ∀ a (π : Claim (n a)), π.image Prod.fst = D a → P a π)
    (holds : ∀ a o, (place a o).1 = i → Entails (Φ a o) (arrow (F a) (g a o) (still (D a))))
    (later : ∀ a, ∀ h ∈ H a, h ∈ inside (F a)) (products : ∀ a o, (place a o).1 = i → ∀ h ∈ H a, g a o * h ∈ H' a)
    (keep : ∀ a, Entails (Ψ a) (Ψ' a))
    (collide : ∀ a o o', (place a o).1 = i → (place a o').1 = i → place a o' ≠ place a o → ∀ h ∈ H a, ∀ h' ∈ H a,
      Entails (Φ a o ⋏ arrow (F a) ((g a o' * h')⁻¹ * (g a o * h)) (still (insert (v a) (D a)))) (Ψ' a)) :
    Spreads e F v Γ (fun a π => π.image Prod.fst = D a) (fun a => (w a + 1) * j a) H' Ψ' := by
  have hκ := hg.listed
  -- For each slot `b`, count the images of `v` under the symmetries that begin with an option of that slot.
  have counted := Derives.count (e := ext e fun a => {γ // γ ∈ inside (F a)} × {π : Claim (n a) // π.image Prod.fst = D a})
    (Z := fun p b => sendsTo F v H place g Φ p.1 p.2.1.1 p.2.2.1 (i, b)) hn.weaken hj.weaken hw.weaken (by unfold sendsTo; writable)
    hΨ'.weaken (fun p => pos p.1) (sendsTo_meet hF hv hplace hg hΦ small i hH hΨ' later collide)
  exact Derives.trans
    (.all (by writable) (by writable) (h.slot hn hF hv hΓ hw hplace hg hΦ small offer i hD hj hH hΨ' allowed holds keep))
    (counted.give counted fun p => .atLeast (fun _ => .cases fun b => .cases fun x =>
      .any ⟨_, products _ x.1.1 (congrArg Prod.fst x.1.2) _ x.2.2⟩ (.right .right)) .rfl)

/-- `θ` moves a point as the option `o` does, provided that the later levels fix the point and the other slots fix its image. -/
def Imitates {n r w : ℕ} {κ : Type} (place : κ → Fin r × Fin w) (g : κ → Perm (Fin n)) (o : κ) (θ : Perm (Fin n)) : Prop :=
  ∀ x, (∀ o', (place o).1 < (place o').1 → g o' x = x) → (∀ o', place o' ≠ place o → g o' (g o x) = g o x) → θ x = g o x

/-- **The pigeonhole principle for symmetries.** Some option can be imitated by a symmetry that also holds `v` still. -/
theorem exists_imitation {E : ∀ a, Fin r → Finset (Fin (n a))} (few : ∀ i, Few e (E · i)) (grows : ∀ a, Monotone (E a))
    (holds : ∀ a o, Entails (Φ a o) (arrow (F a) (g a o) (still (E a (place a o).1)))) (many : ∀ a, n a < (w a + 1) ^ r) :
    ∃ Θ : ∀ a, Finset (κ a × Perm (Fin (n a))), PTime e Θ ∧ (∀ a, ∀ x ∈ Θ a, Imitates (place a) (g a) x.1 x.2) ∧
      Derives e Γ fun a => ⋁ x : Θ a, Φ a x.1.1 ⋏ arrow (F a) x.1.2 (still (insert (v a) (E a (place a x.1.1).1))) := by
  have := fun a => Classical.decEq (κ a)
  have hκ := hg.listed
  have hE : PTime e E := .pi_const fun i => (few i).ptime
  have levels (j i : ℕ) (eq : i + j = r) : ∃ (H : ∀ a, Finset (Perm (Fin (n a)))) (Θ : ∀ a, Finset (κ a × Perm (Fin (n a)))),
      PTime e H ∧ PTime e Θ ∧ (∀ a, ∀ h ∈ H a, ∀ x, (∀ o, i ≤ (place a o).1.val → g a o x = x) → h x = x) ∧
      (∀ a, ∀ x ∈ Θ a, Imitates (place a) (g a) x.1 x.2) ∧
      Spreads e F v Γ (fun a π => ∀ i' : Fin r, i ≤ i'.val → π.image Prod.fst ⊆ E a i') (fun a => (w a + 1) ^ j) H
        fun a => ⋁ x : Θ a, Φ a x.1.1 ⋏ arrow (F a) x.1.2 (still (insert (v a) (E a (place a x.1.1).1))) := by
    induction j generalizing i with
    | zero =>
      exact ⟨fun _ => {1}, fun _ => ∅, by writable, .empty, by simp, by simp,
        spreads_one hn hF hv hΓ (by writable) (by writable) (by simp)⟩
    | succ j ih =>
      obtain ⟨i, rfl⟩ : ∃ i' : Fin r, i'.val = i := ⟨⟨i, by omega⟩, rfl⟩
      obtain ⟨H, Θ, hH, hΘ, later, imitates, spreads⟩ := ih (i + 1) (by omega)
      clear ih
      obtain ⟨O, hO, memO⟩ : ∃ O : ∀ a, Finset (κ a), PTime e O ∧ ∀ a o, o ∈ O a ↔ (place a o).1 = i :=
        ⟨fun a => {o | (place a o).1 = i}, by writable, by simp⟩
      obtain ⟨H', hH', memH⟩ : ∃ H' : ∀ a, Finset (Perm (Fin (n a))), PTime e H' ∧
          ∀ a x, x ∈ H' a ↔ ∃ o, (place a o).1 = i ∧ ∃ h ∈ H a, g a o * h = x :=
        ⟨fun a => (O a).biUnion fun o => (H a).image (g a o * ·), by writable,
          by simp only [Finset.mem_biUnion, Finset.mem_image, memO, implies_true]⟩
      obtain ⟨Θ', hΘ', memΘ⟩ : ∃ Θ' : ∀ a, Finset (κ a × Perm (Fin (n a))), PTime e Θ' ∧ ∀ a x, x ∈ Θ' a ↔ x ∈ Θ a ∨
          ∃ o, (place a o).1 = i ∧ ∃ o', ((place a o').1 = i ∧ place a o' ≠ place a o) ∧
            ∃ h ∈ H a, ∃ h' ∈ H a, (o, (g a o' * h')⁻¹ * (g a o * h)) = x :=
        ⟨fun a => Θ a ∪ (O a).biUnion fun o => ((O a).filter (place a · ≠ place a o)).biUnion fun o' =>
          (H a).biUnion fun h => (H a).image fun h' => (o, (g a o' * h')⁻¹ * (g a o * h)), by writable,
          by simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, memO, implies_true]⟩
      refine ⟨H', Θ', hH', hΘ', fun a _ mem x fixed => ?_, fun a _ mem => ?_, ?_⟩
      · obtain ⟨o, rfl, h, hh, rfl⟩ := (memH _ _).1 mem
        rw [Perm.mul_apply, later a h hh x fun o' le => fixed o' (by omega), fixed o le_rfl]
      · obtain old | ⟨o, rfl, o', ⟨-, ne⟩, h, hh, h', hh', rfl⟩ := (memΘ _ _).1 mem
        · exact imitates a _ old
        · intro x source image
          dsimp only at source image ⊢
          rw [Perm.mul_apply, Perm.inv_eq_iff_eq, Perm.mul_apply, Perm.mul_apply, later a h hh x source,
            later a h' hh' _ fun o'' lt => image o'' fun eq => by simp [eq] at lt, image o' ne]
      · simp only [pow_succ']
        exact (spreads.level hn hF hv hΓ hw hplace hg hΦ small offer i (few i).ptime (by writable) hH hH' (by writable)
          (fun _ => by positivity) (fun a π eq i' le => eq ▸ grows a (Nat.le_of_succ_le le))
          (fun a o eq => eq ▸ holds a o)
          (fun a h hh => mem_inside.2 fun x out => later a h hh x fun o _ => mem_inside.1 (small a o) x out)
          (fun a o eq h hh => (memH _ _).2 ⟨o, eq, h, hh, rfl⟩)
          (fun a => .cases fun x => .any ⟨x.1, (memΘ _ _).2 (.inl x.2)⟩ .rfl)
          (fun a o o' eq eq' ne h hh h' hh' =>
            .any ⟨_, (memΘ _ _).2 (.inr ⟨o, eq, o', ⟨eq', ne⟩, h, hh, h', hh', rfl⟩)⟩ (eq ▸ .rfl))).of_total
          hn hF hv hΓ (few i) (by writable) hH' (by writable) fun a π h => h i le_rfl
  obtain ⟨H, Θ, hH, hΘ, -, imitates, spreads⟩ := levels r 0 (Nat.zero_add r)
  have start := spreads.apply (e' := e) (fun a => a) .self (fun _ => 1) (fun _ => ∅) (fun _ => one_mem _) (by simp)
  exact ⟨Θ, hΘ, imitates, (((Derives.refl hΓ).and (.one hΓ (by simp) hF .empty)).trans start).weaken fun a => .too_many (many a)⟩

end SymmetricActions
