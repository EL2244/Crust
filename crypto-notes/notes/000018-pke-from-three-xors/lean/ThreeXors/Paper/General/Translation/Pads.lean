import ThreeXors.Paper.General.Translation.Probability
import ThreeXors.Paper.General.Translation.Tree

/-! # The two definitions of pads agree

The working definition numbers the keys, lists the products and the masks, and writes an array of tables as one string.
We compare the two for any mask system, and then for those of the tree. -/

namespace ThreeXors.Paper
open Complexity Cryptography Pke.GeneralProof
variable {n v S : ℕ} {ε : ℚ}

/-! ## Spaces of tables -/

theorem blind_iff {W : Set (Fin n)} {f : Table n} : Generic.Blind (n := n) (· ∈ W) f ↔ f ∈ blind W :=
  ⟨fun h _ _ => h _ _, fun h _ _ same => h same⟩

/-- Sums of tables that are each blind to one window form the sum of the spaces of such tables. -/
theorem span_iff {E : Type} {W : E → Set (Fin n)} {G : ThreeXors.Table n → Prop}
    (generators : ∀ g : Table n, G g ↔ ∃ ϑ, g ∈ blind (W ϑ)) (f : Table n) :
    Generic.Span G f ↔ f ∈ ⨆ ϑ, blind (W ϑ) := by
  constructor
  · refine Generic.Span.rec (motive := fun (f : Table n) _ => f ∈ ⨆ ϑ, blind (W ϑ)) (zero_mem _) fun hg _ mem => ?_
    obtain ⟨ϑ, hg⟩ := (generators _).1 hg
    exact add_mem (Submodule.mem_iSup_of_mem ϑ hg) mem
  · intro mem
    have add : ∀ f' : Table n, Generic.Span G f' → Generic.Span G (f + f') := by
      induction mem using Submodule.iSup_induction' with
      | mem ϑ g hg => exact fun _ => .add ((generators g).2 ⟨ϑ, hg⟩)
      | zero => exact fun f' h => (zero_add f').symm ▸ h
      | add g g' _ _ ih ih' => exact fun f' h => (add_assoc g g' f').symm ▸ ih _ (ih' _ h)
    exact add_zero f ▸ add 0 .zero

/-- The arrays with entries in the space M are listed once each. -/
theorem enum_arrays {M : Submodule F2 (Table n)} {Mask : ThreeXors.Table n → Prop}
    (mask : ∀ f : Table n, Mask f ↔ f ∈ M) : Enum (Generic.all fun ζ : Generic.Tables v n => ∀ α β, Mask (ζ α β))
      fun (ζ : Str v → Str v → M) α β => (ζ α β : Table n) :=
  enum_all (fun _ _ same => funext₂ fun α β => Subtype.ext (congrFun₂ same α β)) fun ζ =>
    ⟨fun h => ⟨fun α β => ⟨ζ α β, (mask _).1 (h α β)⟩, rfl⟩, fun ⟨ζ, same⟩ α β => same ▸ (mask _).2 (ζ α β).2⟩

/-! ## One mask system -/

/-- The body of the working definition, for a mask system with the products l, the sets Ω and the masks `Mask`. -/
def PadOnLists {I : Type} (l : List I) (Ω : I → Generic.Window n) (Mask : ThreeXors.Table n → Prop)
    (D : Generic.Window n) (cut : I → Generic.Window n) (v S : ℕ) (ε : ℚ) : Prop :=
  ∃ (r : ℕ) (P Q : Fin (r + 1) → I → ThreeXors.Bits (Fin v) → ThreeXors.Table n),
    (∀ k, ∀ η ∈ l, ∀ α, Generic.Blind (fun x => D x ∨ Ω η x ∧ ¬cut η x) (P k η α) ∧
      Generic.Blind (fun x => D x ∨ Ω η x ∧ cut η x) (Q k η α)) ∧
    Generic.Ind (pairs (List.finRange (r + 1)) (Generic.all fun ζ : Generic.Tables v n => ∀ α β, Mask (ζ α β)))
      (fun (k, ζ) => Generic.Tables.flat fun α β x => ζ α β x + (l.map fun η => P k η α x * Q k η β x).sum)
      (Generic.all fun f : Generic.Tables v n => ∀ α β, Generic.Blind D (f α β)) Generic.Tables.flat S ε

section
variable {Y I : Type} [Fintype Y] {l : List I} {name : Y → I} {M : Submodule F2 (Table n)}
  {Mask : ThreeXors.Table n → Prop} {D : Set (Fin n)}

/-- A uniform mask from M plus the sum of the products looks like a uniform table blind to D. -/
def ProductsHide {Key : Type} [_root_.Finite Key] [Nonempty Key] (P Q : Key → Y → Str v → Table n)
    (M : Submodule F2 (Table n)) (D : Set (Fin n)) (S : ℕ) (ε : ℝ) : Prop :=
  Indist S ε (law fun (p : Key × (Str v → Str v → M)) α β => (p.2 α β : Table n) + ∑ η, P p.1 η α * Q p.1 η β)
    (law fun (f : Str v → Str v → blind D) α β => (f α β : Table n))

theorem productsHide_iff {r : ℕ} (enum : Enum l name) (mask : ∀ f : Table n, Mask f ↔ f ∈ M)
    (P Q : Fin (r + 1) → I → Str v → Table n) :
    ProductsHide (fun k η => P k (name η)) (fun k η => Q k (name η)) M D S ε ↔
      Generic.Ind (pairs (List.finRange (r + 1)) (Generic.all fun ζ : Generic.Tables v n => ∀ α β, Mask (ζ α β)))
        (fun p => Generic.Tables.flat fun α β x =>
          p.2 α β x + List.sum (α := Fin 2) (l.map fun η => (P p.1 η α x * Q p.1 η β x : F2)))
        (Generic.all fun f : Generic.Tables v n => ∀ α β, Generic.Blind (· ∈ D) (f α β)) Generic.Tables.flat S ε := by
  let flat (F : Str v → Str v → Table n) (q : Str v × Str v × Str n) : F2 := F q.1 q.2.1 q.2.2
  refine (indist_map_iff (f := flat) (g := fun y α β x => y (α, β, x)) (by fun_prop) (by fun_prop)
    fun _ => rfl).symm.trans (Iff.trans ?_ (indist_iff_lists (ι := Str v × Str v × Str n)
      ((enum_finRange _).pairs (enum_arrays mask)) (enum_arrays fun _ => blind_iff) _ _ ε))
  refine iff_of_eq (congrArg (Indist S ε · _) (law_congr fun p => funext fun ⟨α, β, x⟩ => ?_))
  exact congrArg ((p.2 α β : Table n) x + ·)
    ((Finset.sum_apply ..).trans (enum.sum fun η => P p.1 η α x * Q p.1 η β x).symm)

/-- The two definitions agree for one window D and one choice of the cuts. -/
theorem padOnLists_iff (enum : Enum l name) (distinct : name.Injective) (mask : ∀ f : Table n, Mask f ↔ f ∈ M)
    (Ω cut : I → Generic.Window n) : PadOnLists l Ω Mask (· ∈ D) cut v S ε ↔
      ∃ (Key : Type) (_ : _root_.Finite Key) (_ : Nonempty Key) (P Q : Key → Y → Str v → Table n),
        (∀ k η α, P k η α ∈ blind (D ∪ {x | Ω (name η) x} \ {x | cut (name η) x}) ∧
          Q k η α ∈ blind (D ∪ {x | Ω (name η) x} ∩ {x | cut (name η) x})) ∧ ProductsHide P Q M D S ε := by
  constructor
  · rintro ⟨r, P, Q, blind, secure⟩
    exact ⟨_, inferInstance, inferInstance, _, _,
      fun k η α => (blind k _ (enum.mem.2 ⟨η, rfl⟩) α).imp blind_iff.1 blind_iff.1,
      (productsHide_iff enum mask P Q).2 secure⟩
  · rintro ⟨Key, _, _, P, Q, blind, secure⟩
    obtain ⟨r, ⟨key⟩⟩ := exists_fin_equiv Key
    have extend := (distinct.surjective_comp_right (γ := Str v → Table n)).comp_left (α := Key)
    obtain ⟨P, rfl⟩ := extend P
    obtain ⟨Q, rfl⟩ := extend Q
    refine ⟨r, P ∘ key, Q ∘ key, fun k _ mem α => ?_, (productsHide_iff enum mask (P ∘ key) (Q ∘ key)).1 ?_⟩
    · obtain ⟨η, rfl⟩ := enum.mem.1 mem
      exact (blind (key k) η α).imp blind_iff.2 blind_iff.2
    · rwa [ProductsHide, ← law_equiv (key.prodCongr (.refl _))] at secure

end

/-! ## The tree -/

namespace PadTree

/-- The two definitions agree for one choice of columns and one depth. -/
theorem Columns.Agree.pads_iff {t : PadTree} {col : t.Columns} {number : Generic.Steps → Fin t.n → ℕ}
    (agree : col.Agree number) (e : ℕ) :
    HasPadsOfWidth (fun η : t.Nodes (· < e) × Fin t.ω => nodeSet col η.1) (fun ν : t.Nodes (· = e) => path col ν)
      v S ε ↔ ∀ D cut,
      PadOnLists (Generic.all fun η : _ × Fin t.ω => Generic.IsNode t.κ t.ω t.z η.1 ∧ η.1.length < e)
        (fun η => Generic.setOf t.κ t.ω t.z number η.1)
        (Generic.Span fun g => ∃ ν, Generic.IsNode t.κ t.ω t.z ν ∧ ν.length = e ∧
          Generic.Blind (fun x => D x ∨ Generic.path t.κ t.ω t.z number ν x) g) D cut v S ε := by
  let name (η : t.Nodes (· < e) × Fin t.ω) := (η.1.val.map code, η.2)
  have distinct : name.Injective := (code_injective.list_map.comp Subtype.val_injective).prodMap fun _ _ => id
  have products : Enum (Generic.all fun η => Generic.IsNode t.κ t.ω t.z η.1 ∧ η.1.length < e) name := by
    refine enum_all distinct fun ⟨l, i⟩ => ⟨fun ⟨listed, short⟩ => ?_, ?_⟩
    · obtain ⟨ν, node, rfl⟩ := isNode_iff.1 listed
      exact ⟨(⟨ν, node, by simpa using short⟩, i), rfl⟩
    · rintro ⟨⟨ν, _⟩, ⟨⟩⟩
      exact ⟨isNode_code.2 ν.2.1, by simpa using ν.2.2⟩
  have windows (D : Set (Fin t.n)) (g : Table t.n) : (∃ ν, Generic.IsNode t.κ t.ω t.z ν ∧ ν.length = e ∧
      Generic.Blind (fun x => x ∈ D ∨ Generic.path t.κ t.ω t.z number ν x) g) ↔
        ∃ ν : t.Nodes (· = e), g ∈ blind (D ∪ path col ν) := by
    simp only [isNode_iff, exists_exists_and_eq_and, List.length_map, agree.path_iff, Subtype.exists, ← blind_iff,
      Set.mem_union, exists_prop, and_assoc]
  refine forall_congr' fun D : Set (Fin t.n) =>
    (distinct.surjective_comp_right (γ := Set (Fin t.n))).forall.trans (forall_congr' fun cut => ?_)
  refine Iff.trans ?_ (padOnLists_iff products distinct (span_iff (windows D)) _ (fun η x => x ∈ cut η)).symm
  simp only [name, agree.nodeSet_iff]
  rfl

/-- **The two definitions of pads agree.** -/
theorem hasPads_iff (t : PadTree) (S : ℕ) (ε : ℚ) : t.HasPads S ε ↔ Generic.Pads t.κ (2 ^ t.j) t.z t.n S ε := by
  constructor
  · intro pads number (inRange : t.InRange number) e he
    obtain ⟨col, agree⟩ := inRange.exists_columns
    exact (agree.pads_iff e).1 (pads col e he)
  · intro pads col e he
    obtain ⟨number, inRange, agree⟩ := col.exists_numbers
    exact (agree.pads_iff e).2 (pads number inRange e he)

end PadTree
end ThreeXors.Paper
