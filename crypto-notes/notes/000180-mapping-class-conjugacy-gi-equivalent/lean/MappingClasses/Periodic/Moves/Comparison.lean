import MappingClasses.Periodic.Moves.Orbifold
import MappingClasses.Periodic.Moves.Monodromy

/-!
# Comparing two cyclic covers

Take standard systems in two orbifold groups, with holes of the same orders and weights. By twists we give the first
system the monodromy of the second, and then send one to the other, letter by letter. If the first has more handles, we
collapse the extra ones. But then the kernel of the second monodromy would have fewer homomorphisms to `ℤ/2` than that
of the first, which cannot be if the two covers have the same Euler characteristic. This count stands in for the formula
of Riemann and Hurwitz.
-/

noncomputable section

namespace MappingClasses

open Function

namespace Moves

variable {G G' ι κ : Type} [Group G] [Group G'] {q : ℕ} [NeZero q] {ρ : G →* Multiplicative (ZMod q)}
  {ρ' : G' →* Multiplicative (ZMod q)} {l : List κ} {order : κ → Option ℕ} {a b : κ → G} {a' b' : κ → G'}
  {d : G} {d' : G'}

/-- The blocks `⟨order k, a k, b k⟩`, for `k` in the list `l`. -/
def blocks (l : List κ) (order : κ → Option ℕ) (a b : κ → G) : List (Block G) := l.map fun k => ⟨order k, a k, b k⟩

/-! ## Changing the monodromy -/

omit [NeZero q] in
theorem IsSystem.generates (h : IsSystem ⊤ (blocks l order a b) d) (onto : Surjective ρ) {m : κ → ZMod q}
    (hm : ∀ k, order k = none → m k = (ρ (b k)).toAdd) : Generates (order · = none) (fun k => (ρ (a k)).toAdd) m := by
  intro N mem
  obtain ⟨g, eq⟩ := onto (.ofAdd 1)
  let N' : Subgroup G := N.toSubgroup.comap ρ
  have : (ρ g).toAdd ∈ N := h.isBasis.induction N' (forall_mem_letters.2 (List.forall_mem_map.2 fun k _ => by
    have := mem k
    have := hm k
    show (ρ _).toAdd ∈ N ∧ (ρ _).toAdd ∈ N
    cases kind : order k <;> simp_all [Block.first, Block.second, Block.foot])) g
  rwa [eq] at this

omit [NeZero q] in
/-- The monodromies of the standard systems with given holes and boundary are closed under twists. -/
theorem survivesTwists [DecidableEq κ] (nodup : l.Nodup) (all : ∀ k, k ∈ l) (marks : κ → G) :
    SurvivesTwists (order · = none) fun w m => ∃ a b, IsSystem ⊤ (blocks l order a b) d ∧
      ∀ k, (ρ (a k)).toAdd = w k ∧ (ρ (b k)).toAdd = m k ∧ (order k ≠ none → a k = marks k) := by
  have same {A : List κ} {a b a₁ b₁ : κ → G} (h : ∀ k ∈ A, a₁ k = a k ∧ b₁ k = b k) :
      blocks A order a₁ b₁ = blocks A order a b := List.map_congr_left fun k mem => by rw [(h k mem).1, (h k mem).2]
  have split (A B : List κ) (i) (a b : κ → G) :
      blocks (A ++ i :: B) order a b = blocks A order a b ++ ⟨order i, a i, b i⟩ :: blocks B order a b := by
    simp [blocks]
  constructor
  · rintro w m i ⟨a, b, h, values⟩
    obtain ⟨A, B, rfl⟩ := List.append_of_mem (all i)
    refine ⟨a, fun k => if k = i then b i * a i else b k, ?_, fun k => ?_⟩
    · rw [split] at h ⊢
      rw [same (A := A) (a := a) (b := b) (by grind), same (A := B) (a := a) (b := b) (by grind), ite_eq_left rfl]
      exact h.twist
    · by_cases eq : k = i <;> simp +contextual [eq, values]
  · rintro w m i j ne ⟨a, b, h, values⟩
    obtain ⟨A, B, eq⟩ := List.append_of_mem (all i)
    wlog after : j ∈ B generalizing i j A B
    · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem (show j ∈ A by simpa [eq, after, ne.symm] using all j)
      rw [add_comm (Pi.single i _)]
      exact this j i ne.symm A₁ (A₂ ++ i :: B) (by simp [eq]) (by simp)
    obtain ⟨M, B, rfl⟩ := List.append_of_mem after
    subst eq
    rw [split, split] at h
    obtain ⟨u, v, h'⟩ := h.twist_pair
    refine ⟨a, fun k => if k = i then u * a j * u⁻¹ * b i else if k = j then v * a i * v⁻¹ * b j else b k,
      ?_, fun k => ?_⟩
    · rw [split, split, same (A := A) (a := a) (b := b) (by grind), same (A := M) (a := a) (b := b) (by grind),
        same (A := B) (a := a) (b := b) (by grind), ite_eq_left rfl, ite_eq_right ne.symm, ite_eq_left rfl]
      exact h'
    · refine ⟨(values k).1, ?_, (values k).2.2⟩
      by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj, ne, ne.symm, values, add_comm]
  · rintro w m i handle ⟨a, b, h, values⟩
    obtain ⟨A, B, rfl⟩ := List.append_of_mem (all i)
    refine ⟨fun k => if k = i then a i * b i else a k, b, ?_, fun k => ?_⟩
    · rw [split, handle] at h ⊢
      rw [same (A := A) (a := a) (b := b) (by grind), same (A := B) (a := a) (b := b) (by grind), ite_eq_left rfl]
      exact h.shear
    · by_cases eq : k = i <;> simp +contextual [eq, values, handle]

/-! ## From one system to another -/

/-- `f` takes the letters of the block `X` to those of `Y`. -/
def Block.Maps (f : G →* G') (X : Block G) (Y : Block G') : Prop := f X.first.1 = Y.first.1 ∧ f X.second.1 = Y.second.1

theorem Block.Maps.foot {f : G →* G'} {n : Option ℕ} {a b : G} {a' b' : G'} (h : Block.Maps f ⟨n, a, b⟩ ⟨n, a', b'⟩) :
    f (b * a * b⁻¹) = b' * a' * b'⁻¹ := by
  cases n
  · simp_all [Block.Maps, Block.first, Block.second]
  · exact h.1

/-- A standard system can be sent to any blocks whose holes have suitable orders. -/
theorem IsSystem.exists_hom (h : IsSystem ⊤ (blocks l order a b) d)
    (pow : ∀ k n, order k = some n → a' k ^ n = 1) :
    ∃ f : G →* G', ∀ k ∈ l, Block.Maps f ⟨order k, a k, b k⟩ ⟨order k, a' k, b' k⟩ := by
  let letter {G : Type} [Group G] (a b : κ → G) (i : κ × Bool) :=
    if i.2 then Block.first ⟨order i.1, a i.1, b i.1⟩ else Block.second ⟨order i.1, a i.1, b i.1⟩
  obtain ⟨f, hf⟩ := IsBasis.exists_hom (K := ⊤) (l := l.flatMap fun k => [(k, true), (k, false)]) (letter := letter a b)
    (by simpa [letter, letters, blocks, List.map_flatMap, List.flatMap_map] using h.isBasis)
    (fun i => (letter a' b' i).1) fun (k, i) _ => by
      cases i <;> cases kind : order k <;> simp [letter, kind, Block.first, Block.second, Block.foot, conj_pow, pow]
  exact ⟨f, fun k mem => ⟨hf (k, true) (by simpa), hf (k, false) (by simpa)⟩⟩

/-- If a group and its quotient have equally many homomorphisms to `C`, and only finitely many, then each of them
vanishes on the kernel. -/
theorem apply_eq_one_of_card_eq {C : Type} [Group C] {f : G →* G'} (onto : Surjective f)
    (card : Nat.card (G →* C) = Nat.card (G' →* C)) (finite : Nat.card (G →* C) ≠ 0) (χ : G →* C) {g : G}
    (h : f g = 1) : χ g = 1 := by
  have := Nat.finite_of_card_ne_zero finite
  have injective : Injective fun η : G' →* C => η.comp f := fun _ _ => (MonoidHom.cancel_right onto).1
  obtain ⟨η, rfl⟩ := (injective.bijective_of_nat_card_le card.le).2 χ
  simp [h]

variable {r : ℕ} (onto : Surjective ρ) (onto' : Surjective ρ')
  (rank : Nat.card (ρ.ker →* Multiplicative (ZMod 2)) = 2 ^ r)
  (rank' : Nat.card (ρ'.ker →* Multiplicative (ZMod 2)) = 2 ^ r)

omit [NeZero q] in
include rank rank' in
/-- A map between systems that keeps the monodromy can kill no handle, so it is an isomorphism. -/
theorem IsSystem.bijective {extra : List κ} (h : IsSystem ⊤ (blocks (l ++ extra) order a b) d)
    (h' : IsSystem ⊤ (blocks l order a' b') d') (trivial : ∀ k ∈ extra, order k = none ∧ b' k = 1)
    (pow : ∀ k n, order k = some n → a k ^ n = 1) {f : G →* G'}
    (maps : ∀ k, Block.Maps f ⟨order k, a k, b k⟩ ⟨order k, a' k, b' k⟩) (keeps : ∀ g, ρ' (f g) = ρ g) :
    Bijective f := by
  obtain ⟨f', maps'⟩ := h'.exists_hom (b' := b) pow
  have right (g) : f (f' g) = g := h'.isBasis.induction ((f.comp f').eqLocus (.id _)) (forall_mem_letters.2 <|
    List.forall_mem_map.2 fun k mem =>
      ⟨(congrArg f (maps' k mem).1).trans (maps k).1, (congrArg f (maps' k mem).2).trans (maps k).2⟩) g
  obtain rfl : extra = [] := List.eq_nil_iff_forall_not_mem.2 fun k mem => by
    obtain ⟨handle, one⟩ := trivial k mem
    have killed : f (b k) = 1 := by simpa [handle, one, Block.first] using (maps k).1
    have letter :=
      (mem_letters (L := blocks (l ++ extra) order a b) (List.mem_map_of_mem (List.mem_append_right l mem))).1
    rw [handle] at letter
    obtain ⟨χ, hχ⟩ := h.isBasis.exists_apply_eq (t := b k) letter (Multiplicative.ofAdd (1 : ZMod 2))
    let restriction : ρ.ker →* ρ'.ker :=
      .mk' (fun g => ⟨f g, (keeps g).trans g.2⟩) fun _ _ => Subtype.ext (map_mul f _ _)
    have := apply_eq_one_of_card_eq (f := restriction)
      (fun g => ⟨⟨f' g, (keeps _).symm.trans ((right g).symm ▸ g.2)⟩, Subtype.ext (right g)⟩) (rank.trans rank'.symm)
      (by simp [rank]) (χ.comp ρ.ker.subtype) (g := ⟨b k, by simp [← keeps, killed]⟩) (Subtype.ext killed)
    exact absurd (hχ.symm.trans this) (by decide)
  have left (g) : f' (f g) = g := h.isBasis.induction ((f'.comp f).eqLocus (.id _)) (forall_mem_letters.2 <|
    List.forall_mem_map.2 fun k mem =>
      have back := maps' k (by simpa using mem)
      ⟨(congrArg f' (maps k).1).trans back.1, (congrArg f' (maps k).2).trans back.2⟩) g
  exact ⟨LeftInverse.injective left, RightInverse.surjective right⟩

include onto onto' rank rank'

/-- Two systems whose holes have the same orders and weights correspond under an isomorphism. We may ask that it change
the offset of every hole by the same amount `e`. The list `extra` names the handles that only the first system has. -/
theorem IsSystem.exists_mulEquiv {extra : List κ} (nodup : (l ++ extra).Nodup) (all : ∀ k, k ∈ l ++ extra)
    (h : IsSystem ⊤ (blocks (l ++ extra) order a b) d) (h' : IsSystem ⊤ (blocks l order a' b') d')
    (trivial : ∀ k ∈ extra, order k = none ∧ b' k = 1)
    (holes : ∀ k n, order k = some n → a k ^ n = 1 ∧ a' k ^ n = 1 ∧ ρ' (a' k) = ρ (a k)) (e : Multiplicative (ZMod q)) :
    ∃ θ : G ≃* G', (∀ g, ρ' (θ g) = ρ g) ∧ θ d = d' ∧
      ∀ k, order k ≠ none → ∃ δ, ρ' δ = e ∧ θ (a k) = δ * a' k * δ⁻¹ := by
  classical
  have : Fintype κ := .ofList _ all
  have hole {k} (hk : order k ≠ none) := holes k _ (Option.ne_none_iff_exists'.1 hk).choose_spec
  -- Twist the first system until it has the wanted monodromy, and then send it to the second.
  obtain ⟨a₁, b₁, h₁, values⟩ := (survivesTwists (ρ := ρ) (order := order) (d := d) nodup all a).transitive
    (h.generates onto fun _ _ => rfl)
    (h'.generates onto' (m := fun k => (if order k = none then ρ' (b' k) else ρ' (b' k) / e).toAdd)
      (by simp +contextual))
    (fun k hk => by simp [(hole hk).2.2]) ⟨a, b, h, by simp⟩
  simp only [Multiplicative.toAdd.injective.eq_iff] at values
  obtain ⟨f, maps⟩ := h₁.exists_hom (b' := b') fun k n hk => (holes k n hk).2.1
  replace maps (k) := maps k (all k)
  have keeps (g) : ρ' (f g) = ρ g := h₁.isBasis.induction ((ρ'.comp f).eqLocus ρ) (forall_mem_letters.2 <|
    List.forall_mem_map.2 fun k _ => by
      show ρ' (f _) = ρ _ ∧ ρ' (f _) = ρ _
      rw [(maps k).1, (maps k).2]
      cases kind : order k
      · simp [Block.first, Block.second, (values k).1, (values k).2.1, kind]
      · simp [Block.first, Block.second, Block.foot, (values k).1]) g
  refine ⟨.ofBijective f (h₁.bijective rank rank' h' trivial
    (fun k n hk => (values k).2.2 (by simp [hk]) ▸ (holes k n hk).1) maps keeps), keeps, ?_, fun k hk => ?_⟩
  · have image (l : List κ) : f (boundary (blocks l order a₁ b₁)) = boundary (blocks l order a' b') := by
      induction l with
      | nil => exact map_one f
      | cons k l ih =>
        simp only [blocks, List.map_cons, boundary_cons] at ih ⊢
        rw [map_mul, map_mul, ih, (maps k).2]
        exact congrArg (· * _ * _) (maps k).foot
    have : boundary (blocks extra order a' b') = 1 := List.prod_eq_one <| List.forall_mem_map.2 <|
      List.forall_mem_map.2 fun k mem => by simp [Block.foot, Block.second, trivial k mem]
    show f d = d'
    rw [← h₁.boundary_eq, image, blocks, List.map_append, boundary_append]
    exact (congrArg₂ _ h'.boundary_eq this).trans (mul_one d')
  · refine ⟨(f (b₁ k))⁻¹ * b' k, by simp [keeps, (values k).2.1, hk], ?_⟩
    show f _ = _
    simpa [mul_assoc, (values k).2.2 hk] using congrArg ((f (b₁ k))⁻¹ * · * f (b₁ k)) (maps k).foot

/-- The same, for two systems with the holes in front, of which the first has at least as many handles. -/
theorem IsSystem.exists_mulEquiv_of_sorted {l : List ι} (nodup : l.Nodup) (all : ∀ i, i ∈ l) {n : ι → ℕ} {m u : ι → G}
    {m' u' : ι → G'} {L : List (Block G)} {L' : List (Block G')} (fewer : L'.length ≤ L.length)
    (handles : ∀ X ∈ L, X.order = none) (handles' : ∀ X ∈ L', X.order = none)
    (h : IsSystem ⊤ (l.map (fun i => ⟨some (n i), m i, u i⟩) ++ L) d)
    (h' : IsSystem ⊤ (l.map (fun i => ⟨some (n i), m' i, u' i⟩) ++ L') d')
    (holes : ∀ i, m i ^ n i = 1 ∧ m' i ^ n i = 1 ∧ ρ' (m' i) = ρ (m i)) (e : Multiplicative (ZMod q)) :
    ∃ θ : G ≃* G', (∀ g, ρ' (θ g) = ρ g) ∧ θ d = d' ∧ ∀ i, ∃ δ, ρ' δ = e ∧ θ (m i) = δ * m' i * δ⁻¹ := by
  -- Name the blocks, and give the second system trivial handles.
  let names (k : ℕ) : List (ι ⊕ Fin L.length) := l.map .inl ++ ((List.finRange L.length).take k).map .inr
  have named {G : Type} [Group G] (m u : ι → G) {M : List (Block G)} (le : M.length ≤ L.length)
      (handles : ∀ X ∈ M, X.order = none) : l.map (fun i => ⟨some (n i), m i, u i⟩) ++ M =
        blocks (names M.length) (Sum.elim (some ∘ n) fun _ => none) (Sum.elim m fun k => (M.getD k ⟨none, 1, 1⟩).a)
          (Sum.elim u fun k => (M.getD k ⟨none, 1, 1⟩).b) := by
    simp only [blocks, names, List.map_append, List.map_map]
    refine congrArg _ (List.ext_getElem (by simpa) fun k lt _ => ?_)
    simp only [List.getElem_map, List.getElem_take, List.getElem_finRange, comp_apply, Sum.elim_inr, Fin.cast_mk,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
    rw [← handles _ (List.getElem_mem lt)]
  have whole : names L.length = l.map .inl ++ (List.finRange L.length).map .inr := by
    simp only [names, List.take_of_length_le List.length_finRange.le]
  have split : names L'.length ++ ((List.finRange L.length).drop L'.length).map .inr = names L.length := by
    rw [whole]
    simp only [names, List.append_assoc, ← List.map_append, List.take_append_drop]
  rw [named m u le_rfl handles, ← split] at h
  rw [named m' u' fewer handles'] at h'
  refine (h.exists_mulEquiv onto onto' rank rank' ?_ ?_ h' (List.forall_mem_map.2 fun k mem => ?_)
    (by simp [holes]) e).imp fun θ ⟨keeps, boundary, conj⟩ => ⟨keeps, boundary, fun i => conj (.inl i) (by simp)⟩
  · rw [split, whole]
    simp [List.nodup_append, nodup.map Sum.inl_injective, (List.nodup_finRange _).map Sum.inr_injective]
  · rw [split, whole]
    simp [all]
  · obtain ⟨j, _, rfl⟩ := List.getElem_of_mem mem
    simp

end Moves

end MappingClasses
