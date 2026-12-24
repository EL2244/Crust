import MappingClasses.Compute.Generators

/-!
# Powers and products of lifts

In the modular group, a product may have exponentially many factors. For classes we can afford polynomially many, but it
is not enough to know that each multiplication takes polynomial time, since the codes might keep growing. The paper
bounds them by the submultiplicativity of the norm (Section 6.2). Here we find a product from its action on the deck
group: each factor is a substitution for the generators, and the costs of these substitutions (`Cheap`) add up.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

open Compressed

variable {A : Type} {e : A → Tree} {T T' : A → Triangulation} {x y z : A → Cusp} {φ ψ : A → Perm Cusp} {f g : A → Lift}

/-! ## In the modular group -/

/-- In the modular group, exponents may be written in binary. -/
theorem LiftTime.zpow_of_mem {k : A → ℤ} (hφ : LiftTime e φ) (hk : BTime e k) (mem : ∀ a, φ a ∈ modular) :
    LiftTime e fun a => φ a ^ k a := ((hφ.spelled mem).zpow hk).liftTime

open Classical in
/-- A power of a member of the modular group. For other permutations the value is `1`, so that it can always be
computed. -/
@[irreducible] def modularPow (γ : Perm Cusp) (k : ℤ) : Perm Cusp := if γ ∈ modular then γ ^ k else 1

theorem modularPow_eq {γ : Perm Cusp} (h : γ ∈ modular) (k : ℤ) : modularPow γ k = γ ^ k := by simp [modularPow, h]

@[ptime] theorem LiftTime.modularPow {k : A → ℤ} (hφ : LiftTime e φ) (hk : BTime e k) :
    LiftTime e fun a => modularPow (φ a) (k a) := by
  classical
  refine ((LiftTime.ite (pdec_mem_modular hφ) hφ .one).zpow_of_mem hk fun a => ?_).congr fun a => ?_ <;> split <;>
    simp [MappingClasses.modularPow, *]

open Classical in
/-- The product of a compressed word whose letters are members of the modular group, and `1` for other words. -/
@[irreducible] def modularProd (w : Word Lift) : Lift := if ∀ δ ∈ w.letters, δ.1 ∈ modular then w.toList.prod else 1

theorem modularProd_eq {w : Word Lift} (h : ∀ δ ∈ w.toList, δ.1 ∈ modular) : modularProd w = w.toList.prod := by
  rw [modularProd, ite_eq_left fun δ hδ => h δ (Word.mem_letters.1 hδ)]

@[ptime] theorem ptime_modularProd {w : A → Word Lift} (hw : PTime e w) : PTime e fun a => modularProd (w a) := by
  classical
  unfold modularProd
  refine PTime.dite (by polytime) ?_ (.const 1)
  refine (Spelled.prod (γ := fun _ δ => ofEdge (δ.1 ⊤) (δ.1 0)) hw.restrict (by polytime)).liftTime.ptime.congr fun a =>
    Subtype.ext ((map_list_prod lifts.subtype _).trans (congrArg _ (List.map_congr_left fun δ hδ => ?_)))
  exact (modular.ofEdge_eq (a.2 δ (Word.mem_letters.2 hδ))).symm

/-! ## Products of classes -/

open Classical in
/-- Substitutions on the alphabet `X` can be applied one after another. -/
private theorem ptime_substitutions {ι β : Type} [Coded ι] [Coded β] {L : A → List ι} {X : A → List β} {w : A → Word β}
    {f : ι → β → Word β} (hL : PTime e L) (hX : PTime e X) (hw : PTime e w) (hf : PolyTime fun p : ι × β => f p.1 p.2) :
    PTime e fun a => (L a).foldr (fun i u => u.flatMap fun x => if x ∈ X a then f i x else default) (w a) := by
  let images (a : A) : List (Word β) := default :: (L a).flatMap fun i => (X a).map (f i)
  have bound : PTime e fun a => (L a).length * ((images a).map Word.cost).sum + (w a).cost := by polytime
  refine PTime.listRecursion (σ := fun a (s : List ι) => s.foldr _ (w a))
    (fun a i _ u => u.flatMap fun x => if x ∈ X a then f i x else default) (fun _ _ _ => rfl)
    (Word.smallIf_cheap bound.pbound) (fun a s suffix => ?_) hL hw (by polytime)
  refine Cheap.mono (n := s.length * ((images a).map Word.cost).sum + (w a).cost) ?_
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ suffix.length_le) _) subset_rfl
  induction s with
  | nil => simpa using (w a).cheap
  | cons i s ih =>
    refine ((ih ((List.suffix_cons i s).trans suffix)).flatMap (Word.cheap_list (images a))
      (f := fun x => (if x ∈ X a then f i x else default).toList) fun x => ?_).mono
      (by rw [List.length_cons, Nat.succ_mul]; omega) (by simp)
    split
    exacts [.tail _ (List.mem_flatMap.2 ⟨i, suffix.subset (by simp), List.mem_map_of_mem ‹_›⟩), .head _]

/-- The surface at which a chain of classes from `T` ends. The last class comes first, and each is listed with its
target. -/
private def target (T : Triangulation) (L : List (Triangulation × Lift)) : Triangulation :=
  (L.head?.map Prod.fst).getD T

/-- Each class of the chain begins at the surface where the one before it ends. -/
private def Composable (T : Triangulation) : List (Triangulation × Lift) → Prop
  | [] => True
  | p :: L => IsLift (target T L) p.1 p.2.1 ∧ Composable T L

private theorem Composable.isLift {T : Triangulation} :
    ∀ {L}, Composable T L → IsLift T (target T L) (L.map Prod.snd).prod.1
  | [], _ => .one T
  | _ :: _, h => h.1.mul h.2.isLift

open Classical in
/-- The product of a chain can be applied to cusps. To conjugate a deck transformation by it, we write that as a word in
the generators, and substitute for them once for each class. -/
private theorem ptime_apply_prod {L : A → List (Triangulation × Lift)} (hT : PTime e T) (hL : PTime e L)
    (chain : ∀ a, Composable (T a) (L a)) : PTime (ext e fun _ => Cusp) fun p => ((L p.1).map Prod.snd).prod.1 p.2 := by
  let X (a : A) : List Lift := (T a).generators ++ (L a).flatMap fun p => p.1.generators
  let image (a : A) (γ : Lift) (s : List (Triangulation × Lift)) : Word Lift := s.foldr (fun p u => u.flatMap fun δ =>
    if δ ∈ X a then canFind_factors.run (p.1, p.2 * δ * p.2⁻¹) else default) (canFind_factors.run (T a, γ))
  refine ptime_apply_of_conj (fun a => (chain a).isLift) hT (c := fun a γ => modularProd (image a γ (L a)))
    (ptime_modularProd ?_) fun a γ hγ => ?_
  · exact (ptime_substitutions (f := fun (p : Triangulation × Lift) δ => canFind_factors.run (p.1, p.2 * δ * p.2⁻¹))
      (X := fun p : Σ _, Lift => X p.1) (w := fun p => canFind_factors.run (T p.1, p.2)) hL.weaken (by polytime)
      (by polytime) (by polytime)).congr fun _ => by simp only [image]; congr!
  have right (s) (suffix : s <:+ L a) (chain : Composable (T a) s) :
      (∀ δ ∈ (image a γ s).toList, δ ∈ X a ∧ δ.1 ∈ (target (T a) s).deck) ∧
        (image a γ s).toList.prod = (s.map Prod.snd).prod * γ * (s.map Prod.snd).prod⁻¹ := by
    induction s with
    | nil =>
      obtain ⟨letters, eq⟩ := canFind_factors.spec (T a, γ) hγ
      exact ⟨fun δ hδ => ⟨List.mem_append_left _ (letters δ hδ), (T a).mem_deck_of_mem_generators (letters δ hδ)⟩,
        eq.trans (by simp)⟩
    | cons p s ih =>
      obtain ⟨letters, eq⟩ := ih ((List.suffix_cons p s).trans suffix) chain.2
      rw [show ((p :: s).map Prod.snd).prod * γ * ((p :: s).map Prod.snd).prod⁻¹ =
          p.2 * (image a γ s).toList.prod * p.2⁻¹ by simp [eq, mul_assoc],
        show (image a γ (p :: s)).toList = (image a γ s).toList.flatMap _ from rfl]
      generalize (image a γ s).toList = l at letters
      induction l with
      | nil => simp
      | cons δ l ih =>
        obtain ⟨⟨listed, mem⟩, rest⟩ := List.forall_mem_cons.1 letters
        obtain ⟨new, eq⟩ := canFind_factors.spec (p.1, p.2 * δ * p.2⁻¹) (chain.1.conj_mem mem)
        simp only [List.flatMap_cons, ite_eq_left listed, List.forall_mem_append, List.prod_append, eq, (ih rest).2]
        exact ⟨⟨fun β hβ => ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨p, suffix.subset (by simp), new β hβ⟩),
          p.1.mem_deck_of_mem_generators (new β hβ)⟩, (ih rest).1⟩, by simp [mul_assoc]⟩
  obtain ⟨letters, eq⟩ := right _ (List.suffix_refl _) (chain a)
  rw [modularProd_eq fun δ hδ => Triangulation.deck_le_modular (letters δ hδ).2, eq]
  rfl

/-- The lifts in `L` run between the surfaces `S`, from the last to the first. -/
private def Between (S : ℕ → Triangulation) (L : List Lift) : Prop :=
  ∀ i (h : i < L.length), IsLift (S (i + 1)) (S i) L[i].1

private theorem Between.tail {S : ℕ → Triangulation} {f : Lift} {L : List Lift} (h : Between S (f :: L)) :
    Between (fun i => S (i + 1)) L := fun i lt => h (i + 1) (Nat.succ_lt_succ lt)

private theorem Between.composable {S : ℕ → Triangulation} {L : List Lift} (h : Between S L) :
    Composable (S L.length) (((List.range L.length).map S).zip L) ∧
      target (S L.length) (((List.range L.length).map S).zip L) = S 0 := by
  induction L generalizing S with
  | nil => exact ⟨trivial, rfl⟩
  | cons f L ih =>
    obtain ⟨chain, last⟩ := ih h.tail
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.zip_cons_cons,
      Function.comp_def]
    exact ⟨⟨last.symm ▸ h 0 (by simp), chain⟩, rfl⟩

/-- The product can be computed if the surfaces are given as well. -/
private theorem ptime_prod_of_between {L : A → List Lift} {S : A → ℕ → Triangulation} (hL : PTime e L)
    (hS : PTime (ext e fun _ => ℕ) fun p => S p.1 p.2) (h : ∀ a, Between (S a) (L a)) :
    PTime e fun a => (L a).prod := by
  have apply {L : A → List Lift} {S : A → ℕ → Triangulation} (hL : PTime e L)
      (hS : PTime (ext e fun _ => ℕ) fun p => S p.1 p.2) (h : ∀ a, Between (S a) (L a)) :
      PTime (ext e fun _ => Cusp) fun p => (L p.1).prod.1 p.2 :=
    (ptime_apply_prod (by polytime) (by polytime) fun a => (h a).composable.1).congr fun p => by
      rw [List.map_snd_zip (by simp)]
  have lift (a : A) : IsLift (S a (L a).length) (S a 0) (L a).prod.1 := by
    have := (h a).composable.1.isLift
    rwa [(h a).composable.2, List.map_snd_zip (by simp)] at this
  refine (LiftTime.of_apply lift (by polytime) (by polytime) (apply hL hS h) ?_).ptime
  refine (apply (L := fun a => ((L a).map (·⁻¹)).reverse) (S := fun a i => S a ((L a).length - i)) (by polytime)
    (by polytime) fun a i lt => ?_).congr fun p => by rw [← List.prod_inv_reverse]; rfl
  simp only [List.length_reverse, List.length_map] at lt
  have := (h a ((L a).length - 1 - i) (by omega)).inv
  rw [show (L a).length - 1 - i + 1 = (L a).length - i by omega] at this
  simpa [Nat.sub_sub, Nat.add_comm] using this

/-- A product of lifts between surfaces of polynomial size. The surfaces need not be given: they show that all partial
products are short. -/
theorem ptime_prod_of_isLift {L : A → List Lift} {n : A → ℕ} (hL : PTime e L) (hn : PTime e n)
    (lift : ∀ a, ∃ S : ℕ → Triangulation, (∀ i, (S i).size ≤ n a) ∧
      ∀ i (h : i < (L a).length), IsLift (S (i + 1)) (S i) (L a)[i].1) : PTime e fun a => (L a).prod := by
  choose S small lift using lift
  -- A partial product could be computed quickly from its factors and their surfaces, so its code is short.
  let advice (p : A × ℕ) : List Lift × List Triangulation :=
    ((L p.1).drop p.2, (List.range ((L p.1).length + 1)).map fun i => S p.1 (p.2 + i))
  have short : PSize (fun p : A × ℕ => e p.1) advice := by
    obtain ⟨b, hb, le⟩ := SmallIf.list (n := fun a => (L a).length + 1) (by polytime) (smallIf_size_le hn.pbound)
    exact .pair ((hL.size.pull Prod.fst .self).of_le fun p => size_enc_le_of_sublist (List.drop_sublist ..))
      ((hb.pull Prod.fst .self).of_le fun p => le p.1 _ ⟨by simp, List.forall_mem_map.2 fun _ _ => small _ _⟩)
  have given : PTime (fun p => enc (advice p)) advice := PTree.self
  have fast := ptime_prod_of_between (S := fun p i => (advice p).2.getD i (Classical.arbitrary _)) given.fst
    (by clear_value advice; polytime) fun p i lt => by
      simp only [advice, List.length_drop] at lt
      simpa [advice, show i < (L p.1).length by omega, show i < (L p.1).length + 1 by omega, Nat.add_assoc]
        using lift p.1 (p.2 + i) (by omega)
  obtain ⟨c, le⟩ := fast.size.pull_of_size id short
  -- Knowing that, we simply multiply.
  exact PTime.listRecursion (σ := fun _ (s : List Lift) => s.prod) (fun _ f _ g => f * g) (fun _ _ _ => rfl)
    (P := fun a g => (enc g).size ≤ ((e a).size + 1) ^ c) ⟨_, ⟨c, fun _ => le_rfl⟩, fun _ _ => id⟩
    (fun a s suffix => List.suffix_iff_eq_drop.1 suffix ▸ le (a, _)) hL (.const 1) (by polytime)

/-- A power of a class can be computed if its exponent is polynomial. -/
theorem LiftTime.pow_of_isLift {n : A → ℕ} (hT : PTime e T) (hφ : LiftTime e φ) (hn : PTime e n)
    (lift : ∀ a, IsLift (T a) (T a) (φ a)) : LiftTime e fun a => φ a ^ n a :=
  (LiftTime.val (ptime_prod_of_isLift (L := fun a => List.replicate (n a) ⟨φ a, hφ.mem a⟩) (n := fun a => (T a).size)
    (by polytime) (by polytime) fun a => ⟨fun _ => T a, fun _ => le_rfl, by simp [lift]⟩)).congr (by simp)

open Classical in
/-- A power of a class of `T`. For other lifts the value is `1`, so that it can always be computed. -/
@[irreducible] def Triangulation.power (T : Triangulation) (f : Lift) (n : ℕ) : Lift :=
  if IsLift T T f.1 then f ^ n else 1

theorem IsLift.power_eq {T : Triangulation} {f : Lift} (h : IsLift T T f.1) (n : ℕ) : T.power f n = f ^ n := by
  simp [Triangulation.power, h]

@[ptime] theorem ptime_power {n : A → ℕ} (hT : PTime e T) (hf : PTime e f) (hn : PTime e n) :
    PTime e fun a => (T a).power (f a) (n a) := by
  classical
  unfold Triangulation.power
  refine PTime.dite (by polytime) ?_ (.const 1)
  exact (LiftTime.pow_of_isLift hT.restrict (.val hf.restrict) hn.restrict fun a => a.2).ptime

open Classical in
/-- A product of classes of `T`, and `1` for other lists. -/
@[irreducible] def Triangulation.product (T : Triangulation) (L : List Lift) : Lift :=
  if ∀ f ∈ L, IsLift T T f.1 then L.prod else 1

theorem Triangulation.product_eq {T : Triangulation} {L : List Lift} (h : ∀ f ∈ L, IsLift T T f.1) :
    T.product L = L.prod := by
  rw [product, ite_eq_left h]

@[ptime] theorem ptime_product {L : A → List Lift} (hT : PTime e T) (hL : PTime e L) :
    PTime e fun a => (T a).product (L a) := by
  classical
  unfold Triangulation.product
  refine PTime.dite (by polytime) ?_ (.const 1)
  exact ptime_prod_of_isLift hL.restrict (PTime.restrict (f := fun a => (T a).size) (by polytime)) fun a =>
    ⟨fun _ => T a.1, fun _ => le_rfl, fun _ _ => a.2 _ (List.getElem_mem _)⟩

end MappingClasses
