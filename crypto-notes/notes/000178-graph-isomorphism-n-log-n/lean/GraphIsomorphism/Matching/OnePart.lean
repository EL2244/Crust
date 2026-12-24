import GraphIsomorphism.Configurations.Base.Main
import GraphIsomorphism.Configurations.Computing
import GraphIsomorphism.Configurations.Queries
import Shared.Complexity.PermGroups.Colorings
import Shared.Complexity.PermGroups.Homomorphisms

/-!
# The isomorphisms between two parts (Proposition 10.1, Case 1)

There are three situations in which we can compute all isomorphisms of a configuration: only the colors of points
matter, the oracle accepts it, or it has a base (Corollary 8.2).
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv Finset PermGroups Pointwise

section
variable {V C : Type}

/-- The isomorphisms of `χ` on the tuples of length up to `l` can be computed, in one of the three ways. -/
def Tractable [Fintype V] (l : ℕ) (χ : List V → C) : Prop :=
  l = 1 ∨ l = 7 ∧ IsQuery χ ∨ 7 < l ∧ ∃ u, u.length < l ∧ IsBase χ u

/-- The colors of the tuples over `Δ`, after they have been moved by `τ`. -/
def onPart (χ : List V → C) (Δ : Finset V) (τ : Perm V) (z : List {v // v ∈ Δ}) : C := χ (z.map fun v => τ v.1)

variable [DecidableEq V] {χ χ' : List V → C} {Δ Δ' : Finset V} {l : ℕ}

/-- The permutations that map `Δ` onto `Δ'` and preserve the colors of its tuples of length up to `l`. -/
def localIsos (l : ℕ) (χ χ' : List V → C) (Δ Δ' : Finset V) : Set (Perm V) :=
  {g | g • Δ = Δ' ∧ ∀ u : List V, (∀ v ∈ u, v ∈ Δ) → u.length ≤ l → χ' (u.map g) = χ u}

/-- Once `Δ'` is identified with `Δ`, these are the extensions of the isomorphisms between two configurations on `Δ`. -/
theorem localIsos_eq {τ : Perm V} (hτ : τ • Δ = Δ') : localIsos l χ χ' Δ Δ' =
    {g | ∃ t ∈ configIsos l (onPart χ Δ 1) (onPart χ' Δ τ), ∀ v, g v.1 = τ (t v).1} := by
  subst hτ
  refine Set.ext fun g => ⟨fun ⟨onto, colors⟩ => ?_, fun ⟨t, colors, agree⟩ => ⟨?_, fun u sub len => ?_⟩⟩
  · refine ⟨Perm.subtypePerm (τ⁻¹ * g) (MulAction.mem_stabilizer_finset.1 (show (τ⁻¹ * g) • Δ = Δ by
      rw [mul_smul, onto, inv_smul_smul])), fun z len => ?_, fun v => (τ.apply_symm_apply _).symm⟩
    refine .trans (congrArg χ' ?_) (colors (z.map Subtype.val) (List.forall_mem_map.2 fun v _ => v.2) (by lengths))
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun v _ => τ.apply_symm_apply _
  · refine eq_of_subset_of_card_le (image_subset_iff.2 fun v hv => ?_) (by rw [card_smul_finset, card_smul_finset])
    exact mem_smul_finset.2 ⟨_, (t ⟨v, hv⟩).2, (agree ⟨v, hv⟩).symm⟩
  · lift u to List {v // v ∈ Δ} using sub
    refine .trans (congrArg χ' ?_) (colors u (by rwa [List.length_map] at len))
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun v _ => agree v

end

variable {α : Type} {O : α → Oracle} {e : α → Tree} {V C : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  [∀ a, DecidableEq (V a)] [∀ a, Coded (C a)] {χ χ' : ∀ a, List (V a) → C a} {l size price : α → ℕ}
  {Δ Δ' : ∀ a, Finset (V a)}

/-- A coset of permutations of `Δ` is extended to the other points in all possible ways. -/
theorem ptime_extensions {τ : ∀ a, Perm (V a)} {M : ∀ a, Set (Perm {v // v ∈ Δ a})} (hV : Listed e V) (hΔ : PTime e Δ)
    (hτ : PTime e τ) (hM : PTime e M) (coset : ∀ a, IsCoset (M a)) :
    PTime e fun a => {g : Perm (V a) | ∃ t ∈ M a, ∀ v, g v.1 = τ a (t v).1} := by
  refine PTime.of_fibers (fun a t => {g : Perm (V a) | ∀ v, g v.1 = τ a (t v).1}) hV hM ?_ coset
    (fun a t _ => ⟨τ a * Perm.ofSubtype t, fun v => congrArg (τ a) (Perm.ofSubtype_apply_coe t v)⟩)
    fun a s _ t _ u _ x hx y hy z hz v => ?_
  · refine PTime.congr (f := fun p : With fun a t => t ∈ M a =>
      transporter (Set.univ : Set (Perm (V p.1.1))) (Δ p.1.1) fun v => τ p.1.1 (Perm.ofSubtype p.1.2 v))
      (by polytime) fun p => Set.ext fun g => ?_
    exact ⟨fun h => ⟨trivial, fun v hv => (h ⟨v, hv⟩).trans (congrArg _ (Perm.ofSubtype_apply_coe p.1.2 ⟨v, hv⟩).symm)⟩,
      fun h v => (h.2 v v.2).trans (congrArg _ (Perm.ofSubtype_apply_coe _ v))⟩
  · have : y⁻¹ (z v) = (t⁻¹ (u v)).1 := y.symm_apply_eq.2 (by rw [hz v, hy]; simp)
    exact (congrArg x this).trans (hx _)

variable (hV : Listed e V) (hχ : PTime (ext e fun a => List (V a)) fun p => χ p.1 p.2)
  (hχ' : PTime (ext e fun a => List (V a)) fun p => χ' p.1 p.2)
include hV hχ hχ'

theorem ptime_configIsos_one : PTime e fun a => configIsos 1 (χ a) (χ' a) := by
  classical
  refine PTime.congr (f := fun a => if χ' a [] = χ a [] then colorIsos (fun v => χ a [v]) fun v => χ' a [v] else ∅)
    (by polytime) fun a => Set.ext fun g => ?_
  split_ifs with same
  · refine ⟨fun h v => h [v] le_rfl, ?_⟩
    rintro h (_ | ⟨v, _ | _⟩) len
    exacts [same, h v, by simp at len]
  · exact ⟨fun h => same (h [] (Nat.zero_le _)), False.elim⟩

variable (hl : PTime e l) (time : PBound e fun a => (Fintype.card (V a) + 1) ^ l a)
include hl time

/-- **Corollary 8.2.** An isomorphism is determined by the image of a base. We try all pairs of tuples. -/
theorem ptime_configIsos_of_base (base : ∀ a, ∃ u, u.length < l a ∧ IsBase (χ a) u) :
    PTime e fun a => configIsos (l a) (χ a) (χ' a) := by
  classical
  have tuples := ptime_tuplesUpTo hV hl time
  refine (PTime.coePerms (T := fun a => ((tuplesUpTo (V a) (l a) ×ˢ tuplesUpTo (V a) (l a)).image fun u =>
      pick (colorIsos (fun v => χ a (v :: u.1)) fun v => χ' a (v :: u.2))).filter fun g =>
        ∀ u ∈ tuplesUpTo (V a) (l a), χ' a (u.map fun v => g v) = χ a u) hV (by polytime)).congr
    fun a => Set.ext fun g => ?_
  simp only [mem_coe, mem_filter, mem_image, mem_product, mem_tuplesUpTo]
  refine ⟨fun iso => ⟨?_, iso⟩, And.right⟩
  obtain ⟨u, len, base⟩ := base a
  have agrees := pick_mem (C := colorIsos (fun v => χ a (v :: u)) fun v => χ' a (v :: u.map g))
    ⟨g, fun v => iso (v :: u) len⟩
  refine ⟨(u, u.map g), by lengths, Equiv.ext fun v => g.symm_apply_eq.1 (base ?_)⟩
  beta_reduce
  rw [← iso (_ :: u) len, List.map_cons, apply_symm_apply]
  exact agrees v

variable (oracle : Answers O e size price)
include oracle

/-- The three situations together. At most one query is made. -/
theorem computes_configIsos (tractable : ∀ a, Tractable (l a) (χ a)) (fits : ∀ a, Fintype.card (V a) ≤ size a) :
    Computes O e price fun a => configIsos (l a) (χ a) (χ' a) := by
  refine .branch (l · = 1) (by polytime) ?_ (.branch (l ·.1 = 7) (by polytime) ?_ ?_)
  · -- Only the colors of points matter.
    exact (ptime_configIsos_one (χ := fun p : {a // l a = 1} => χ p.1) (χ' := fun p => χ' p.1)
      (by polytime) (by polytime) (by polytime)).computes.congr fun p => by rw [p.2]
  · -- The oracle is asked.
    refine (oracle (fun p : {p : {a // ¬l a = 1} // l p.1 = 7} => p.1.1) (by input) (fun p => χ p.1.1)
      (fun p => χ' p.1.1) (hV.pull _ (by input)) (by polytime) (by polytime) (fun p => ?_) fun p => fits _).congr
      fun p => by rw [p.2]
    exact (((tractable p.1.1).resolve_left p.1.2).resolve_right fun h => h.1.ne' p.2).2
  · -- There is a base.
    exact PTime.computes <| ptime_configIsos_of_base (by polytime) (by polytime) (by polytime) (by polytime)
      (time.pull _ .self) fun p => (((tractable p.1.1).resolve_left p.1.2).resolve_left fun h => p.2 h.1).2

/-- The isomorphisms from the part `Δ` of `χ` to the part `Δ'` of `χ'` are computed with at most one query. -/
theorem computes_localIsos (hΔ : PTime e Δ) (hΔ' : PTime e Δ') (tractable : ∀ a, Tractable (l a) (onPart (χ a) (Δ a) 1))
    (fits : ∀ a, #(Δ a) ≤ size a) : Computes O e price fun a => localIsos (l a) (χ a) (χ' a) (Δ a) (Δ' a) := by
  -- Identify the two parts by some `τ`, compute the isomorphisms on `Δ`, and extend them.
  obtain ⟨τ, hτ, onto⟩ : ∃ τ : ∀ a, Perm (V a), PTime e τ ∧ ∀ a (g : Perm (V a)), g • Δ a = Δ' a → τ a • Δ a = Δ' a :=
    ⟨_, (PTime.mapsOnto hV hΔ hΔ').pick, fun a g hg => pick_mem (C := {g | g • Δ a = Δ' a}) ⟨g, hg⟩⟩
  have inner := computes_configIsos (χ := fun a => onPart (χ a) (Δ a) 1) (χ' := fun a => onPart (χ' a) (Δ a) (τ a))
    (.coeFinset hΔ) (by polytime) (by polytime) hl
    (time.of_le fun a => Nat.pow_le_pow_left (Nat.succ_le_succ (Fintype.card_subtype_le _)) _) oracle tractable
    fun a => (Fintype.card_coe _).trans_le (fits a)
  have extend := ptime_extensions (e := ext e fun a => Set (Perm {v // v ∈ Δ a})) (Δ := fun p => Δ p.1)
    (τ := fun p => τ p.1) (M := fun p => hull p.2) (by polytime) hΔ.weaken hτ.weaken PTime.var.hull
    fun _ => isCoset_hull
  refine (inner.map
    (g := fun a M => if τ a • Δ a = Δ' a then {g : Perm (V a) | ∃ t ∈ hull M, ∀ v, g v.1 = τ a (t v).1} else ∅)
    (.ite (by polytime) extend (by polytime))).congr fun a => ?_
  split_ifs with h
  · rw [(isCoset_configIsos ..).hull_eq, localIsos_eq h]
  · exact Set.eq_empty_of_forall_notMem fun g hg => h (onto a g hg.1)

end GraphIsomorphism
