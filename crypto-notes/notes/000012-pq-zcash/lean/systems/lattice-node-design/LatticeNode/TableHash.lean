import LatticeNode.PastaField
import LatticeNode.Evidence
/-! A hash over the design's field, given as the table of the calls that one run makes. -/
namespace LatticeNode.Table

/-- tag, input, output -/
abbrev Row := Tag × List Fp × Fp

def look : List Row → Tag → List Fp → Option Fp
  | [], _, _ => none
  | r :: l, t, x => if r.1 = t ∧ r.2.1 = x then some r.2.2 else look l t x
theorem look_mem {l t x y} (h : look l t x = some y) : (t, x, y) ∈ l := by
  induction l with
  | nil => cases h
  | cons r l ih =>
    unfold look at h; split at h
    · next e => obtain ⟨rfl, rfl⟩ := e; cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

def Call (tbl : List Row) (t : Tag) (x : List Fp) (y : Fp) : Prop :=
  (look tbl t x).isSome = true ∧ (look tbl t x).getD 0 = y
instance (tbl t x y) : Decidable (Call tbl t x y) := by unfold Call; infer_instance
theorem Call.mem {tbl t x y} (h : Call tbl t x y) : (t, x, y) ∈ tbl := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 a
  rw [e]; exact look_mem e
theorem Call.inj {tbl t x t' x' y} (d : (tbl.map (·.2.2)).Nodup) (h : Call tbl t x y) (h' : Call tbl t' x' y) :
    t = t' ∧ x = x' := by
  have := List.inj_on_of_nodup_map d h.mem h'.mem rfl
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1, this.2.1⟩

/-- Epochs have 4096 blocks, and the rows of tag x 0 name the sets. -/
noncomputable def env (tbl : List Row) (d : (tbl.map (·.2.2)).Nodup) (Sig : Fp → Fp → Fp → Fp → Prop) : Env Fp where
  H := fun t x => (look tbl t x).getD 0
  Q := fun t x => (look tbl t x).isSome = true
  nocoll := fun _ _ _ _ a b e => Call.inj d ⟨a, e⟩ ⟨b, rfl⟩
  cast := fp_cast
  Named := fun nm S => ∃ l, Call tbl (.x 0) l nm ∧ S = lin l
  named_fn := by rintro _ _ _ ⟨l, a, rfl⟩ ⟨l', b, rfl⟩; rw [(a.inj d b).2]
  Sig := Sig
  EL := 4096
  EL_pos := by decide

variable {tbl d Sig}
theorem no_row {t y} (h : ∀ r ∈ tbl, r.1 = t → r.2.2 ≠ y) (l) : ¬ (env tbl d Sig).Hs t l y :=
  fun e => h _ (Call.mem e) rfl rfl
theorem hyp : Hyp (env tbl d Sig) 5 where
  ns := five_nonsquare
  name_node := by rintro _ _ l ⟨l', a, _⟩ e; cases (a.inj d e).1
/-- an output of the empty leaf's tag is neither a name nor a node -/
theorem dead {l z} (h : Call tbl (.x 1) l z) : Dead (env tbl d Sig) z :=
  dead_empty (l := l) h (by rintro _ ⟨l', a, _⟩; cases (a.inj d h).1)

end LatticeNode.Table
