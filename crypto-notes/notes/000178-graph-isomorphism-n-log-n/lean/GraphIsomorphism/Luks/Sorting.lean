import GraphIsomorphism.Strings.Basic
import Shared.Complexity.PermGroups.Colorings
import Shared.Complexity.PermGroups.Homomorphisms

/-!
# Sorting the columns (Lemma 11.4)

If the kernel `J` of `G` on `D` is a Young subgroup, then all that matters about a string is how often each letter
occurs in each orbit of `J`. What remains is an instance on the set of these orbits.
-/

noncomputable section

namespace GraphIsomorphism.Sorting

open Complexity Equiv Finset PermGroups Pointwise

section
variable {V L : Type} [DecidableEq V] [DecidableEq L] {G : Subgroup (Perm V)} {D S S' : Finset V} {x y : V → L}
  {g : Perm V}

/-- The letters in `S`, with their multiplicities. -/
def tally (x : V → L) (S : Finset V) : Finset (L × ℕ) := S.image fun v => (x v, #{w ∈ S | x w = x v})

theorem tally_smul : tally y (g • S) = tally (fun v => y (g v)) S := by
  rw [tally, tally, smul_finset_def, image_image]
  refine image_congr fun v _ => Prod.ext rfl ?_
  dsimp only [Function.comp]
  rw [filter_image, card_image_of_injective _ (MulAction.injective g)]
  rfl

omit [DecidableEq V] in
theorem count_le_of_tally (h : tally x S = tally y S') (l : L) : #{w ∈ S | x w = l} ≤ #{w ∈ S' | y w = l} := by
  obtain zero | ⟨v, hv⟩ := eq_empty_or_nonempty {w ∈ S | x w = l}
  · simp [zero]
  obtain ⟨mem, rfl⟩ := mem_filter.1 hv
  obtain ⟨w, -, eq⟩ := mem_image.1 (h.le (mem_image_of_mem _ mem))
  rw [← (Prod.mk.inj eq).2, (Prod.mk.inj eq).1]

variable [Fintype V]

/-- The orbits of the kernel. -/
def classes (G : Subgroup (Perm V)) (D : Finset V) : Finset (Finset V) := univ.image fun v => orb (fixing G D) v

/-- The instance on the set of classes. -/
def quotient (G : Subgroup (Perm V)) (D : Finset V) (x y : V → L) :
    Instance {S // S ∈ classes G D} {S // S ∈ classes G D} (Finset (L × ℕ)) :=
  ⟨induced G (classes G D), univ, fun S => tally x S.1, fun S => tally y S.1⟩

theorem invariant_classes (inv : Invariant G D) : Invariant G (classes G D) := fun g hg =>
  forall_mem_image.2 fun v _ => by
    have sub {g} (hg : g ∈ G) (v : V) : g • orb (fixing G D) v ⊆ orb (fixing G D) (g • v) :=
      image_subset_iff.2 fun w hw => by
        obtain ⟨j, hj, rfl⟩ := mem_orb.1 hw
        exact mem_orb.2 ⟨_, inv.conj_mem_fixing hg hj, by rw [mul_smul, inv_smul_smul, mul_smul]⟩
    refine mem_image.2 ⟨g • v, mem_univ _, Subset.antisymm ?_ (sub hg v)⟩
    rw [subset_smul_finset_iff]
    exact (sub (G.inv_mem hg) _).trans (by rw [inv_smul_smul])

/-- An element matches the tallies exactly if it can be corrected to an isomorphism by an element of the kernel. -/
theorem mem_solution_iff (inv : Invariant G D) (young : IsYoung (fixing G D)) (hg : g ∈ G) :
    restrictTo (classes G D) g ∈ (quotient G D x y).solution ↔ ∃ j ∈ fixing G D, g * j ∈ colorIsos x y := by
  have acts := restrictTo_apply (invariant_classes inv g hg)
  trans ∀ v, tally y (g • orb (fixing G D) v) = tally x (orb (fixing G D) v)
  · refine (and_iff_right ⟨g, hg, acts⟩).trans ⟨fun h v => ?_, fun h S _ => ?_⟩
    · exact (congrArg _ (acts ⟨_, mem_image_of_mem _ (mem_univ v)⟩)).symm.trans (h _ (mem_univ _))
    · obtain ⟨v, -, eq⟩ := mem_image.1 S.2
      exact (congrArg (tally y) (acts S)).trans (show _ = tally x S.1 from eq ▸ h v)
  constructor
  · -- Sort: equal tallies give a bijection that keeps the classes and matches the letters.
    intro h
    have fiber (z : V → L) (v l) : #{w | (orb (fixing G D) w, z w) = (orb (fixing G D) v, l)} =
        #{w ∈ orb (fixing G D) v | z w = l} := congrArg _ <| Finset.ext fun w => by
      rw [mem_filter_univ, mem_filter, Prod.mk.injEq]
      exact and_congr_left' ⟨fun eq => eq ▸ mem_orb_self, orb_eq⟩
    have same (k : Finset V × L) : {w // (orb (fixing G D) w, x w) = k} ≃ {w // (orb (fixing G D) w, y (g w)) = k} :=
      Fintype.equivOfCardEq <| by
        obtain ⟨S, l⟩ := k
        rw [Fintype.card_subtype, Fintype.card_subtype]
        by_cases ex : ∃ v, orb (fixing G D) v = S
        · obtain ⟨v, rfl⟩ := ex
          have eq := tally_smul.symm.trans (h v)
          rw [fiber, fiber]
          exact le_antisymm (count_le_of_tally eq.symm l) (count_le_of_tally eq l)
        · simp [not_exists.1 ex]
    have spec (v) := Prod.mk.inj (Equiv.ofFiberEquiv_map same v)
    exact ⟨.ofFiberEquiv same, young.mem_iff.2 fun v => (spec v).1 ▸ mem_orb_self, fun v => (spec v).2⟩
  · rintro ⟨j, hj, iso⟩ v
    conv_lhs => rw [← invariant_orb.smul_eq hj, ← mul_smul, tally_smul, funext iso]

end

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (L a)] [∀ a, DecidableEq (L a)] {G : ∀ a, Subgroup (Perm (V a))}
  {D : ∀ a, Finset (V a)} {x y : ∀ a, V a → L a} (hG : PTime e G) (hD : PTime e D) (hx : PTime e x) (hy : PTime e y)
  (inv : ∀ a, Invariant (G a) (D a))

include hG hD hx hy inv

theorem ptime_quotient : PTime e fun a => quotient (G a) (D a) (x a) (y a) := by
  have hV : Listed e V := hx.listed
  have hS : PTime e fun a => classes (G a) (D a) := by polytime
  have := PTime.induced PAct.self.finset hG hS fun a => invariant_classes (inv a)
  polytime [Listed.coeFinset]

/-- **Lemma 11.4.** Matching two strings on the columns comes down to the instance on the set of classes. -/
theorem computes {c : α → ℕ} (young : ∀ a, IsYoung (fixing (G a) (D a)))
    (h : Computes O e c fun a => (quotient (G a) (D a) (x a) (y a)).solution) :
    Computes O e c fun a => (G a : Set (Perm (V a))) ∩ colorIsos (x a) (y a) := by
  refine h.finish fun e' he hM => ?_
  replace hG : PTime e' G := hG.pull id he
  replace hD : PTime e' D := hD.pull id he
  replace hx : PTime e' x := hx.pull id he
  replace hy : PTime e' y := hy.pull id he
  have hV : Listed e' V := hx.listed
  have coset (a) : IsCoset (quotient (G a) (D a) (x a) (y a)).solution := isCoset_isos invariant_univ
  -- Take the preimage of its solution in `G`, and correct each generator by an element of the kernel.
  refine .liftCoset (fun a => fixing (G a) (D a)) (.preimage_restrictTo PAct.self.finset hG (by polytime) hM
    (fun a => invariant_classes (inv a)) coset fun _ => isos_subset) ?_
    (fun a => (isCoset_coe _).preimage ((invariant_classes (inv a)).isCosetHom fun _ h => h) (coset a))
    (fun a => (isCoset_coe _).inter (isCoset_colorIsos ..))
    (fun a g hg => ⟨hg.1, (mem_solution_iff (inv a) (young a) hg.1).2 ⟨1, one_mem _, hg.2⟩⟩)
    (fun a g hg _ => (inv a).conj_mem_fixing (groupOf_le (fun _ h _ h' => mul_mem (inv_mem h.1) h'.1) hg))
    fun a g hg => ?_
  · refine PTime.congr (PTime.young_inter_colorIsos
      (α := With fun a g => g ∈ G a ∧ restrictTo (classes (G a) (D a)) g ∈ (quotient (G a) (D a) (x a) (y a)).solution)
      (J := fun p => fixing (G p.1.1) (D p.1.1)) (g := fun p => p.1.2)
      (x := fun p => x p.1.1) (y := fun p => y p.1.1) (by polytime) (by polytime) (by polytime)
      (by polytime) fun _ => young _) fun p => Set.ext fun m => ?_
    exact ⟨fun h => ⟨mem_smul_iff.2 h.2, h.1.2⟩, fun h =>
      ⟨⟨by simpa using mul_mem p.2.1 (fixing_le (mem_smul_iff.1 h.1)), h.2⟩, mem_smul_iff.1 h.1⟩⟩
  · obtain ⟨j, hj, iso⟩ := (mem_solution_iff (inv a) (young a) hg.1).1 hg.2
    exact ⟨g * j, ⟨mul_mem hg.1 (fixing_le hj), iso⟩, by simpa using hj⟩

end GraphIsomorphism.Sorting
