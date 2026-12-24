import ThreeXors.Background.Translation.EnumeratingLists
import ThreeXors.GeneralTheorem.ExplicitTree.NodesAsLists

/-! # The two definitions of pads agree

The working definitions state Definition 18.10 with lists and predicates (`Generic.Pads`), and the proofs state it with
subspaces and distributions (`PadsI`). This file matches their ingredients one by one. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Finset Pke.Keys

variable {n v s : ℕ}

/-- Blindness to a window, as a predicate and as a subspace. -/
theorem blind_iff {W : Generic.Window n} {A : Finset (Fin n)} (h : ∀ x, W x ↔ x ∈ A) {f : Table (Fin n)} :
    Generic.Blind W f ↔ f ∈ Bl A :=
  ⟨fun H x x' e => H x x' fun i hi => e i (mt (h i).2 hi), fun H x x' e => H x x' fun i hi => e i (mt (h i).1 hi)⟩

/-- Sums of tables from given spaces, as an inductive predicate and as a subspace. -/
theorem span_iff {J : Type} {G : Table (Fin n) → Prop} {M : J → Keys.Sub (Fin n)} (h : ∀ g, G g ↔ ∃ j, g ∈ M j)
    {f : Table (Fin n)} : Generic.Span (n := n) G f ↔ f ∈ ⨆ j, M j := by
  have forward {f : ThreeXors.Table n} (H : Generic.Span (n := n) G f) :
      @Membership.mem (Table (Fin n)) _ _ (⨆ j, M j) f := by
    induction H with
    | zero => exact Submodule.zero_mem _
    | add a _ ih => exact let ⟨j, hj⟩ := (h _).1 a; Submodule.add_mem _ (Submodule.mem_iSup_of_mem j hj) ih
  have add {f g : ThreeXors.Table n} (H : Generic.Span (n := n) G f) (H' : Generic.Span (n := n) G g) :
      Generic.Span (n := n) G fun x => f x + g x := by
    induction H with
    | zero => exact (funext fun x => (zero_add (g x : F2)).symm : g = fun x => 0 + g x) ▸ H'
    | @add a b m _ ih => exact (funext fun x => (add_assoc (a x : F2) (b x) (g x)).symm :
        (fun x => a x + (b x + g x)) = fun x => a x + b x + g x) ▸ .add m ih
  refine ⟨forward, fun H => Submodule.iSup_induction M (motive := fun f => Generic.Span (n := n) G f) H
    (fun j g hg => ?_) .zero fun _ _ => add⟩
  exact (funext fun x => add_zero (g x) : (fun x => g x + 0) = g) ▸ Generic.Span.add (n := n) ((h g).2 ⟨j, hg⟩) .zero

/-- The list of all arrays with entries in M has each such array exactly once. -/
theorem enum_arrays {G : Table (Fin n) → Prop} {M : Keys.Sub (Fin n)} (h : ∀ g, G g ↔ g ∈ M) :
    Enum (Generic.all fun ζ : Generic.Tables v n => ∀ α β, G (ζ α β)) fun (t : V v × V v → M) α β => (t (α, β)).1 :=
  enum_all (fun _ _ e => funext fun i => Subtype.ext (congrFun (congrFun e i.1) i.2))
    fun ζ => ⟨fun H => ⟨fun i => ⟨ζ i.1 i.2, (h _).1 (H _ _)⟩, rfl⟩, fun ⟨t, e⟩ α β => e ▸ (h _).2 (t (α, β)).2⟩

/-- Indistinguishability does not depend on whether an array of tables is written as one string. -/
theorem indist_flat_iff {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {ε : ℝ}
    (X : Ω → V v × V v → Table (Fin n)) (Y : Ω' → V v × V v → Table (Fin n)) :
    ((law fun ω (q : V v × V v × V n) => X ω (q.1, q.2.1) q.2.2) ≈[s, ε]
      law fun ω (q : V v × V v × V n) => Y ω (q.1, q.2.1) q.2.2) ↔ law X ≈[s, ε] law Y :=
  ⟨fun h => h.map_proj (f := fun (t : V v × V v × V n → F2) (i : V v × V v) (x : V n) => t (i.1, i.2, x)) (by fun_prop),
    fun h => h.map_proj (f := fun (t : V v × V v → Table (Fin n)) (q : V v × V v × V n) => t (q.1, q.2.1) q.2.2)
      (by fun_prop)⟩

/-- The two definitions agree on a single pad, once their indices, windows and masks are matched. -/
theorem pad_iff {T : PadTree (Fin n)} {I : Type} {Y : List I} {ix : T.Node → I} (inj : Function.Injective ix)
    (hY : Enum Y ix) {D : Finset (Fin n)} {S : T.Node → Finset (Fin n)} {Mask : Table (Fin n) → Prop}
    (hM : ∀ g, Mask g ↔ g ∈ T.mask D) {D' : Generic.Window n} (hD : ∀ x, D' x ↔ x ∈ D) {W₀ W₁ : I → Generic.Window n}
    (h₀ : ∀ y x, W₀ (ix y) x ↔ x ∈ T.win D S y 0) (h₁ : ∀ y x, W₁ (ix y) x ↔ x ∈ T.win D S y 1) (ε : ℚ) :
    (∃ (r : ℕ) (P Q : Fin (r + 1) → I → ThreeXors.Bits (Fin v) → ThreeXors.Table n),
      (∀ k, ∀ η ∈ Y, ∀ α, Generic.Blind (W₀ η) (P k η α) ∧ Generic.Blind (W₁ η) (Q k η α)) ∧
      Generic.Ind
        (ThreeXors.pairs (List.finRange (r + 1)) (Generic.all fun ζ : Generic.Tables v n => ∀ α β, Mask (ζ α β)))
        (fun (k, ζ) => Generic.Tables.flat fun α β x => ζ α β x + (Y.map fun η => P k η α x * Q k η β x).sum)
        (Generic.all fun t : Generic.Tables v n => ∀ α β, Generic.Blind D' (t α β)) Generic.Tables.flat s ε) ↔
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (P Q : Ω → T.Node → V v → Table (Fin n)),
      (∀ k y a, P k y a ∈ Bl (T.win D S y 0)) ∧ (∀ k y b, Q k y b ∈ Bl (T.win D S y 1)) ∧
      (law fun (p : Ω × (V v × V v → T.mask D)) (i : V v × V v) =>
        (p.2 i : Table (Fin n)) + ∑ y, P p.1 y i.1 * Q p.1 y i.2)
        ≈[s, ε] law fun (t : V v × V v → Bl D) (i : V v × V v) => (t i : Table (Fin n)) := by
  -- For the same factors P and Q, the two definitions ask for the same indistinguishability.
  have key {r : ℕ} (P Q : Fin (r + 1) → I → V v → Table (Fin n)) :
      Generic.Ind
        (ThreeXors.pairs (List.finRange (r + 1)) (Generic.all fun ζ : Generic.Tables v n => ∀ α β, Mask (ζ α β)))
        (fun (k, ζ) => Generic.Tables.flat fun α β x => ζ α β x +
          List.sum (α := Fin 2) (Y.map fun η => P k η α x * Q k η β x))
        (Generic.all fun t : Generic.Tables v n => ∀ α β, Generic.Blind D' (t α β)) Generic.Tables.flat s ε ↔
      (law fun (p : Fin (r + 1) × (V v × V v → T.mask D)) (i : V v × V v) =>
        (p.2 i : Table (Fin n)) + ∑ y, P p.1 (ix y) i.1 * Q p.1 (ix y) i.2)
        ≈[s, ε] law fun (t : V v × V v → Bl D) (i : V v × V v) => (t i : Table (Fin n)) := by
    refine (ind_iff (ι := V v × V v × V n) ((enum_finRange _).pairs (enum_arrays hM))
      (enum_arrays (G := Generic.Blind D') fun _ => blind_iff hD) _ _ s ε).trans
      (Iff.trans (iff_of_eq ?_) (indist_flat_iff _ _))
    refine congrArg (fun μ => μ ≈[s, (ε : ℝ)] _) (law_congr fun p => funext fun q => ?_)
    rw [Pi.add_apply, Finset.sum_apply]
    exact congrArg (fun c : F2 => (p.2 (q.1, q.2.1)).1 q.2.2 + c)
      (hY.sum fun η => P p.1 η q.1 q.2.2 * Q p.1 η q.2.1 q.2.2)
  constructor
  · rintro ⟨r, P, Q, bl, sec⟩
    exact ⟨_, inferInstance, inferInstance, fun k y => P k (ix y), fun k y => Q k (ix y),
      fun k y a => (blind_iff (h₀ y)).1 (bl k _ (hY.mem.2 ⟨y, rfl⟩) a).1,
      fun k y a => (blind_iff (h₁ y)).1 (bl k _ (hY.mem.2 ⟨y, rfl⟩) a).2, (key P Q).1 sec⟩
  -- For the converse, number the keys and extend the factors by zero.
  · rintro ⟨Ω, _, _, P, Q, hP, hQ, sec⟩
    obtain ⟨r, ⟨e⟩⟩ := exists_fin_equiv Ω
    let P' (k : Fin (r + 1)) : I → V v → Table (Fin n) := Function.extend ix (P (e k)) 0
    let Q' (k : Fin (r + 1)) : I → V v → Table (Fin n) := Function.extend ix (Q (e k)) 0
    have eP (k y) : P' k (ix y) = P (e k) y := inj.extend_apply ..
    have eQ (k y) : Q' k (ix y) = Q (e k) y := inj.extend_apply ..
    refine ⟨r, P', Q', fun k η m a => ?_, (key P' Q').2 ?_⟩
    · obtain ⟨y, rfl⟩ := hY.mem.1 m
      exact ⟨(blind_iff (h₀ y)).2 (eP k y ▸ hP _ y a), (blind_iff (h₁ y)).2 (eQ k y ▸ hQ _ y a)⟩
    · simp only [eP, eQ]
      exact law_equiv (e.prodCongr (.refl (V v × V v → T.mask D))) (fun p (i : V v × V v) =>
        (p.2 i : Table (Fin n)) + ∑ y, P p.1 y i.1 * Q p.1 y i.2) ▸ sec

variable {κ ω z : ℕ} {hω : 0 < ω} {hz : 0 < z} {C : Codes} (label : Fin n → C.Label) {col : Generic.Steps → Fin n → ℕ}
  {col' : Fin n → (shape κ hω hz).Node → ∀ φ, Fin ((shape κ hω hz).cols φ)}

/-- The index of a product in the tree truncated at depth e, with its node written in numbers. -/
def index (col' : Fin n → (shape κ hω hz).Node → ∀ φ, Fin ((shape κ hω hz).cols φ)) (e : ℕ)
    (y : ((Shape.system (floor κ hω hz n) label col').padTree (Fin ω) e 0).Node) : Generic.Steps × Fin ω :=
  (nodeAsList y.1.1, y.2)

theorem index_inj (e : ℕ) : Function.Injective (index label col' e) := fun _ _ h =>
  Prod.ext (Subtype.ext (nodeAsList_injective (congrArg Prod.fst h))) (Prod.mk.inj h).2

/-- The two definitions sum over the same products. -/
theorem enum_index (e : ℕ) :
    Enum (Generic.all fun η : Generic.Steps × Fin ω => Generic.IsNode κ ω z η.1 ∧ η.1.length < e)
      (index label col' e) :=
  enum_all (index_inj label e) fun η => ⟨fun ⟨a, b⟩ => let ⟨ν, h⟩ := isNode_iff.1 a
    ⟨(⟨ν, (length_nodeAsList ν).symm.trans_lt (h ▸ b)⟩, η.2), Prod.ext h rfl⟩,
    fun ⟨y, h⟩ => h ▸ ⟨isNode_iff.2 ⟨_, rfl⟩, (length_nodeAsList y.1.1).trans_lt y.1.2⟩⟩

/-- The two definitions have the same masks. -/
theorem mask_iff (h : SameColumns col col') (e : ℕ) {D : Finset (Fin n)} {D' : Generic.Window n}
    (hD : ∀ x, D' x ↔ x ∈ D) (g : Table (Fin n)) :
    Generic.Span (fun g => ∃ ν, Generic.IsNode κ ω z ν ∧ ν.length = e ∧
      Generic.Blind (fun x => D' x ∨ Generic.path κ ω z col ν x) g) g ↔
      g ∈ ((Shape.system (floor κ hω hz n) label col').padTree (Fin ω) e 0).mask D := by
  have one (ν : (shape κ hω hz).Node) (x) : D' x ∨ Generic.path κ ω z col (nodeAsList ν) x ↔
      x ∈ D ∪ (Shape.system (floor κ hω hz n) label col').path ν := (or_congr (hD x) (path_iff h)).trans mem_union.symm
  refine span_iff fun g => ⟨fun ⟨ν, a, b, c⟩ => ?_, fun ⟨ν, c⟩ =>
    ⟨nodeAsList ν.1, isNode_iff.2 ⟨_, rfl⟩, (length_nodeAsList ν.1).trans ν.2, (blind_iff (one ν.1)).2 c⟩⟩
  obtain ⟨ν, rfl⟩ := (isNode_iff (hω := hω) (hz := hz)).1 a
  exact ⟨⟨ν, (length_nodeAsList ν).symm.trans b⟩, (blind_iff (one ν)).1 c⟩

/-- Translate the columns, and apply `pad_iff`. The labels play no part in a pad. -/
theorem padsIff : PadsIff := by
  classical
  intro κ ω z n s ε hω hz
  -- The two definitions agree on each pad, for the same columns, depth, window D and cuts S.
  have main {C : Codes} (label : Fin n → C.Label) {col}
      {col' : Fin n → (shape κ hω hz).Node → ∀ φ, Fin ((shape κ hω hz).cols φ)}
      (h : SameColumns col col') (e : ℕ) {D : Finset (Fin n)} {D' : Generic.Window n} (hD : ∀ x, D' x ↔ x ∈ D)
      {S : ((Shape.system (floor κ hω hz n) label col').padTree (Fin ω) e 0).Node → Finset (Fin n)}
      {S' : Generic.Steps × Fin ω → Generic.Window n} (hS : ∀ y x, S' (index label col' e y) x ↔ x ∈ S y) :=
    pad_iff (v := 4 * (ω * (ω * z))) (s := s) (S := S) (index_inj label e) (enum_index label e)
      (mask_iff label h e hD) hD
      (W₀ := fun η x => D' x ∨ Generic.setOf κ ω z col η.1 x ∧ ¬S' η x)
      (W₁ := fun η x => D' x ∨ Generic.setOf κ ω z col η.1 x ∧ S' η x)
      (fun y x => (or_congr (hD x) ((and_congr (setOf_iff h) (not_congr (hS y x))).trans mem_sdiff.symm)).trans
        mem_union.symm)
      (fun y x => (or_congr (hD x) ((and_congr (setOf_iff h) (hS y x)).trans mem_inter.symm)).trans mem_union.symm) ε
  constructor
  · intro H _ _ C label col' e he D S
    obtain ⟨col, same, ok⟩ := exists_columns_as_numbers col'
    exact (main label same e (fun _ => Iff.rfl) (S' := fun η x => ∃ y, index label col' e y = η ∧ x ∈ S y)
      fun y x => ⟨fun ⟨_, a, b⟩ => index_inj label e a ▸ b, fun b => ⟨y, rfl, b⟩⟩).1 (H col ok e he _ _)
  · intro H col ok e he D S
    obtain ⟨col', same⟩ := exists_columns_of_numbers (hω := hω) (hz := hz) ok
    let label (_ : Fin n) : (Codes.mk Unit Unit Unit Unit Unit Unit).Label :=
      ⟨id, fun _ _ _ => true, fun _ => true, fun _ => none⟩
    exact (main label same e (D := univ.filter D) (fun x => (mem_filter_univ x).symm)
      (S := fun y => univ.filter (S (index label col' e y))) fun y x => (mem_filter_univ x).symm).2
      (H hω hz label col' e he _ _)

end Pke.GeneralProof
