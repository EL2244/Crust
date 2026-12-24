import Superquadratic.Definitions.Tautologies
import Superquadratic.UpperBounds.Lookup
/-!
# Short arguments about one bucket

A record is a tile whose bits are formulas. What a constraint says of every tile in a bucket holds for any record that lies
there. If a constraint says that some tile in a bucket has a property, the first such tile is a record with that property.
-/
namespace Superquadratic.UpperBounds
open ProofSystems.Frege
variable [Parameters]

abbrev Record := TileOf (Formula Variable)

/-- The first tile that satisfies φ among these positions of the bucket. -/
def firstAmong (B : Bucket) (φ : Record → Formula Variable) : List Position → Record
  | [] => fun _ _ _ => .const false
  | p :: rest => fun c part k =>
    branch (.var (.occupied B p) ⋏ φ (tileAt B p)) (tileAt B p c part k) (firstAmong B φ rest c part k)

/-- The first tile in the bucket that satisfies φ. -/
def firstIn (B : Bucket) (φ : Record → Formula Variable) : Record := firstAmong B φ (List.finRange _)

variable [Budget]

/-- Words and buckets count as short, and the memories can be searched. -/
class MemoriesFit : Prop where
  positions_le : 21 * μ + 1 ≤ breadth
  addresses_le : 2 ^ (7 * μ) ≤ atomSize

variable [fit : MemoriesFit]

instance : Short (List.finRange (21 * μ + 1)) := ⟨by simpa using fit.positions_le⟩
instance : Short (List.finRange (21 * μ)) := ⟨by simpa using Nat.le_of_succ_le fit.positions_le⟩
instance : Addressable (7 * μ) := ⟨le_trans (by omega) fit.positions_le, fit.addresses_le⟩
instance : Addressable μ := .of_le (n := 7 * μ) inferInstance (by omega)
instance : Short [Part.id, .f, .g] := .of_le (by decide)
instance : Short [Corner.here, .right, .up, .diagonal] := .of_le (by decide)

variable {Γ : Context Variable} {c d e : ℕ} {θ : Record} {B : Bucket} {φ : Record → Formula Variable}

/-- The bits of the record are small enough to be treated as variables. -/
def Named (θ : Record) : Prop := ∀ c part k, Sized 1 (θ c part k)

/-! ## Equal labels -/

section
variable {L L' L'' : Part → Fin (21 * μ) → Formula Variable}

theorem Derives.label_bit (h : Γ ⊢[c, d] sameLabel L L') (part : Part) (k : Fin (21 * μ)) :
    Γ ⊢[c, d + 6] L part k ⇔ L' part k :=
  (all_elim h part (by cases part <;> simp)).bit k

theorem Derives.label_intro [NeZero c] (h : ∀ part k, Γ ⊢[c, d] L part k ⇔ L' part k) : Γ ⊢[c, d + 12] sameLabel L L' :=
  all_intro fun part => all_intro (h part)

theorem Derives.label_symm [NeZero c] (h : Γ ⊢[c, d] sameLabel L L') : Γ ⊢[c, d + 20] sameLabel L' L :=
  label_intro fun part k => (h.label_bit part k).symm

theorem Derives.label_trans [NeZero c] (h : Γ ⊢[c, d] sameLabel L L') (h' : Γ ⊢[c, e] sameLabel L' L'') :
    Γ ⊢[c, max d e + 23] sameLabel L L'' :=
  label_intro fun part k => ((h.label_bit part k).trans (h'.label_bit part k)).mono

end

/-! ## Equal records -/

/-- A short argument shows that records with the same bits agree on φ. -/
def Extensional (φ : Record → Formula Variable) : Prop :=
  ∀ (Γ : Context Variable) (d : ℕ) (ϑ θ : Record), (∀ c part k, Γ ⊢[1, d] ϑ c part k ⇔ θ c part k) →
    Γ ⊢[1, d + 100] φ ϑ ⇔ φ θ

/-- Proves `Extensional φ` by descending through the connectives of φ. -/
macro "extensional" : tactic => `(tactic| (
  intro Γ d ϑ θ same
  simp only [liesIn, someIn, everyIn, sameLabel, equal]
  repeat' with_reducible first
    | apply Derives.and_congr | apply Derives.or_congr | apply Derives.imp_congr | apply Derives.iff_congr
    | apply Derives.plus_congr | refine Derives.all_congr fun _ => ?_ | refine Derives.any_congr fun _ => ?_
  all_goals first
    | exact (same _ _ _).mono (Nat.le_add_right _ _) | exact Derives.refl Sized.var | exact Derives.refl Sized.const
    | exact Derives.refl (Sized.mono (d := 1) (by apply_assumption))))

omit fit in
theorem Extensional.sized (hφ : Extensional φ) (hθ : ∀ c part k, Sized d (θ c part k)) : Sized (d + 101) (φ θ) :=
  (hφ ⟨.const true, 0⟩ _ θ θ fun c part k => .refl (hθ c part k)).sized.of_iff

theorem extensional_liesIn (B : Bucket) : Extensional (liesIn · B) := by extensional

/-! ## Every tile, and some tile -/

/-- What holds for every tile in a bucket holds for a record that lies in it. -/
theorem Derives.everyIn_elim (h : Γ ⊢[1, d] everyIn B φ) (lies : Γ ⊢[1, e] liesIn θ B)
    (hφ : Extensional φ := by extensional) : Γ ⊢[1, max d e + 130] φ θ := by
  refine any_elim lies (List.mem_finRange ·) fun p here => ?_
  have same c part k := ((here.right.all_elim c (by cases c <;> simp)).label_bit part k)
  exact ((hφ _ _ (tileAt B p) θ same).replace ((all_elim h.weaken p (List.mem_finRange p)).mp here.left)).mono

theorem sized_firstAmong (hφ : Extensional φ) {l : List Position} [hl : Short l] (c part k) :
    Sized 105 (firstAmong B φ l c part k) := by
  have size : (firstAmong B φ l c part k).size ≤ (l.length + 1) * atomSize ^ 103 := by
    clear hl
    have := atomSize_pow_pos 102
    have : _ ≤ atomSize ^ 103 := mul_atomSize_pow_le le_atomSize 102
    induction l with
    | nil => simp only [firstAmong, Formula.size, List.length_nil]; omega
    | cons p l ih =>
      have : (φ (tileAt B p)).size ≤ atomSize ^ 102 := (hφ.sized (d := 1) fun _ _ _ => .var).size_le
      rw [List.length_cons, add_mul]
      simp only [firstAmong, branch, tileAt, Formula.size]; omega
  have length : l.length + 1 ≤ atomSize ^ 2 := by have := hl.length_le.trans breadth_le; have := le_atomSize; nlinarith
  exact ⟨size.trans ((Nat.mul_le_mul_right _ length).trans (pow_add ..).ge)⟩

/-- If some tile in a bucket satisfies φ, then the first one lies there and satisfies φ. -/
theorem Derives.someIn_elim (h : Γ ⊢[1, d] someIn B φ) (hφ : Extensional φ) :
    Γ ⊢[1, d + 400] liesIn (firstIn B φ) B ⋏ φ (firstIn B φ) := by
  let good (θ : Record) := liesIn θ B ⋏ φ θ
  let found (p : Position) : Formula Variable := .var (.occupied B p) ⋏ φ (tileAt B p)
  have transfer {Δ d e} {ϑ θ : Record} (same : ∀ c part k, Δ ⊢[1, d] θ c part k ⇔ ϑ c part k) (h : Δ ⊢[1, e] good ϑ) :
      Δ ⊢[1, max (d + 107) e + 5] good θ :=
    ((and_congr (extensional_liesIn B Δ d θ ϑ same) (hφ Δ d θ ϑ same)).symm.replace h).mono
  have sized_found p : Sized 102 (found p) := .and .var (hφ.sized (d := 0) fun _ _ _ => .var)
  have good_of_found {Δ p} (h : Δ ⊢[1, 110] found p) : Δ ⊢[1, 130] good (tileAt B p) := by
    have same := all_intro (Γ := Δ) (c := 1) (l := [Corner.here, .right, .up, .diagonal]) fun c =>
      label_intro (L := tileAt B p c) (L' := tileAt B p c) fun _ _ => refl (d := 0) .var
    have lies : Δ ⊢[1, 120] liesIn (tileAt B p) B := any_intro (List.mem_finRange p) (h.left.and same).mono
      ((extensional_liesIn B).sized (θ := tileAt B p) fun _ _ _ => .var)
    exact (lies.and h.right).mono
  refine (mp (list_induction (d := 390) (fun l => any l found ⇒ good (firstAmong B φ l)) ?_ fun p l _ => ?_) h).mono
  · exact scheme (.const false ⇒ X 0) [good _] (List.forall_mem_singleton.2
      (.and ((extensional_liesIn B).sized fun _ _ _ => .const) (hφ.sized fun _ _ _ => .const)))
  have rest := sized_firstAmong (B := B) (l := l) hφ
  refine suppose (.imp (Sized.any sized_found).mono (.and ((extensional_liesIn B).sized rest) (hφ.sized rest))) fun ih => ?_
  refine suppose (A := found p ⋎ any l found) (.or (sized_found p).mono (.any sized_found)) fun some => ?_
  refine excluded_middle (sized_found p) (fun yes => ?_) fun no => ?_
  · exact (transfer (fun c part k => branch_true yes .var (rest c part k)) (good_of_found yes.mono)).mono
  · exact (transfer (fun c part k => branch_false no .var (rest c part k))
      (ih.weaken.weaken.mp (some.weaken.resolve no))).mono

end Superquadratic.UpperBounds
