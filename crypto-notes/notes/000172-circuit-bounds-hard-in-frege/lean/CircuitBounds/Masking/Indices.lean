import CircuitBounds.Masking.Locality
/-!
# Every gate involves at most two indices (Definition 11.2)

A gate of a generator involves the index of its key. A gate of a round involves the index of the round and that of the row.
The gates that add `Vⱼ` and `Wⱼ` involve `j`. The copies involve no index at all. Unlike in the paper, neither do the partial
sums of the `Vⱼ + Wⱼ`, since the tag and the content of one cell give them.
-/
noncomputable section
namespace CircuitBounds.Masking.Layer
variable {n q m : ℕ} {U : SeededCircuit n} {Key Y : Type} (L : Layer U q m Key)

/-- **Lemma 11.4**, as a property of a wire: for all but two indices, it reads one cell. -/
def InvolvesTwo (w : Wire (Situation U (Keys U q Key)) n) : Prop :=
  ∃ j j' : Option (Fin q), ∀ i, j ≠ some i → j' ≠ some i → L.ReadsOneCell i w

/-- Every wire of the masked circuit has to involve at most two indices, and to be an atom once the keys are fixed. -/
abbrev design : Design (Situation U (Keys U q Key)) n := U.disguise L.InvolvesTwo

theorem allows_input : L.design.AllowsFunctionsOf fun _ α => α := fun φ =>
  ⟨⟨none, none, fun _ _ _ => .of_keys (fun _ => φ) fun _ _ _ _ => rfl⟩, fun _ _ α => .const (φ α)⟩

theorem allows_key (l : Fin q) (g : Site U) : L.design.AllowsFunctionsOf fun x α => (x.key l g, α) := fun φ =>
  ⟨⟨some l, none, fun i other _ => .of_keys (fun κ α => φ (κ l g, α)) fun κ ω α same => by
    simp only [same l (by simpa using other)]⟩, fun κ _ α => .const (φ (κ l g, α))⟩

theorem allows_copy (a : Fin U.size) (σ : Pos m) : L.design.Allowed (L.copy a σ) :=
  ⟨⟨none, none, fun i _ _ => L.copy_reads i a σ⟩, fun κ f α => (U.value_isAtomic f α a).comp fun value =>
    hide ((L.strings κ).pointer (home U a α) a.castSucc) value ((L.strings κ).decoys (home U a α) a) σ⟩

/-- With the keys fixed, everything on an edge is a function of the value that it carries. So only the indices matter. -/
theorem allows_on_edge {g : Site U} {e : Fin 2} (view : Edge q (Pos m) → Bool → Y) (j j' : Option (Fin q))
    (reads : ∀ (φ : Y → Bool) i, j ≠ some i → j' ≠ some i →
      L.ReadsOneCell i fun x α => φ (view (L.edge g e x α) (trueValue g e x α))) :
    L.design.AllowsFunctionsOf fun x α => view (L.edge g e x α) (trueValue g e x α) := fun φ =>
  ⟨⟨j, j', reads φ⟩, fun κ f α =>
    (U.nodeValue_isAtomic f α (carried U g e)).comp fun value => φ (view ((L.strings κ).edge α g e) value)⟩

theorem allows_edge {g : Site U} {e : Fin 2} (real : carried U g e = source U g e) :
    AllowsEdge L.design (L.edge g e) (trueValue g e) where
  round lane l σ := by
    refine L.allows_on_edge (fun E y => (E.usedIn l, E.row y lane l (σ + E.shift lane l))) (some l) lane.1
      fun φ i other avoids => .of_choice fun ω α => ?_
    let E := (L.strings ω).edge α g e
    refine ⟨_, row_reads real avoids l.isLt.le (σ + E.shift lane l), fun entry => φ (E.usedIn l, entry), fun x same => ?_⟩
    have used : (L.edge g e x α).usedIn l = E.usedIn l := usedIn_eq (same l (by simpa using other)) α
    have shift : (L.edge g e x α).shift lane l = E.shift lane l :=
      congrArg (fun u : Pos m × Pos m × _ => (if lane.2 then 0 else u.1) - u.2.1) used
    simp only [used, shift, row]
  part j σ := by
    refine L.allows_on_edge (fun E y => (E.row y (j, false) q σ, E.row y (j, true) q σ)) j none fun φ i avoids _ => ?_
    let entry (tag : Lane q → Bool) (result : Bool) (lane : Lane q) := tag lane + if lane = .main then result else 0
    have last (b) (E : Edge q (Pos m)) (y) : E.row y (j, b) q σ = entry (E.tag i σ) (E.result y σ) (j, b) :=
      E.row_eq_tag y avoids σ
    simp only [last]
    exact L.tag_and_result_read i g e σ fun tag result => φ (entry tag result (j, false), entry tag result (j, true))
  result σ := by
    refine L.allows_on_edge (fun E y j => E.part y j σ) none none fun φ i _ _ => ?_
    obtain ⟨parts, ofTag⟩ := Edge.exists_parts_of_tag (P := Pos m) i
    simp only [ofTag]
    exact L.tag_and_result_read i g e σ fun tag result => φ (parts tag result)

end CircuitBounds.Masking.Layer
