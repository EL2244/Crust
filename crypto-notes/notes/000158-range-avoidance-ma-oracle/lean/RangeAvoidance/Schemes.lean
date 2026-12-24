import RangeAvoidance.Halving.Reading
import RangeAvoidance.Checksums
import RangeAvoidance.Encoding
import RangeAvoidance.Layers.Rules
import RangeAvoidance.Fields.Irreducible

/-!
# The order of choices (Lemma 8.8 and the start of Section 8)

First the fields are fixed: the first irreducible polynomial of each degree, found with NP questions. They give the
checksums, which are computed in layers and therefore have an encoding. Its length involves neither `G` nor the blocks,
so the length of a block can be chosen last.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

variable {α Ω : Type} {e : α → Tree} {K : Questions Ω} {N h : α → ℕ}

/-- The local views take one layer, since a child is at the position itself or at its neighbour in the direction `d`. -/
theorem inLayers_view (hN : PTime e N) (hh : PTime e h) :
    InLayers (ext e fun a => Fin (h a + 2)) fun p (c : Labeling (N p.1) (h p.1)) => c.view p.2.val := by
  have packed : Packed e fun a => Fin (h a + 1) → Str (N a) := by ptime
  refine (InLayers.of_local hh.weaken (packed.pull Sigma.fst ptree_ext) (fun (p : Σ a, Fin (h a + 2)) pos v =>
    (orZero (v none) p.2.val, fun b : F2 =>
      orZero (v ((List.finRange (h p.1)).find? fun j => decide (j.val = p.2.val ∧ pos j ≠ b))) (p.2.val + 1)))
    (by ptime)).congr fun p c pos => ?_
  simp only [around_none]
  refine Prod.ext rfl (funext fun b => congrArg (fun x => orZero (c x) (p.2.val + 1)) (funext fun i => ?_))
  simp only [setBit, neighbour]
  cases found : (List.finRange (h p.1)).find? fun j => decide (j.val = p.2.val ∧ pos j ≠ b) with
  | none =>
    have same : i.val = p.2.val → pos i = b := by simpa using List.find?_eq_none.1 found i (List.mem_finRange i)
    simpa using fun at_d => (same at_d).symm
  | some j =>
    obtain ⟨at_d, ne⟩ : j.val = p.2.val ∧ pos j ≠ b := by simpa using List.find?_some found
    by_cases eq : j = i
    · subst eq; simp [at_d, F2.add_one_eq_of_ne ne.symm]
    · simp [eq, ← at_d, Fin.val_inj, Ne.symm eq]

/-- **Lemma 8.8.** The checksums of a labeling have an efficient encoding. -/
theorem exists_schemes {fields : ∀ a, Moduli (h a + 8)} (hN : PTime e N) (hh : PTime e h) (hfields : PTime e fields) :
    ∃ S : ∀ a, Scheme (N a) (h a), Scheme.Efficient e S := by
  obtain ⟨C, hC⟩ := exists_checksums (V := fun a => View (N a)) (q := fun a => precision (N a)) hh hfields (by ptime)
    (by unfold precision; ptime)
  have packed : Packed e fun a => Fin (h a + 1) → Str (N a) := by ptime
  have top : InLayers e fun a (c : Labeling (N a) (h a)) => c.row 0 :=
    (InLayers.id hh packed).map (fun _ labels => orZero labels 0) (by ptime)
  have reports : InLayers e fun a => report (C a) :=
    top.pair (InLayers.pi (F := fun a (d : Fin (h a + 2)) (c : Labeling (N a) (h a)) => (C a).sums (c.view d.val))
      ((inLayers_view hN hh).andThen (hC.sums.pull Sigma.fst ptree_ext) hh.weaken) hh (by ptime)) hh
  obtain ⟨E, hE⟩ := reports.encodable hh hfields packed
  exact ⟨fun a => ⟨C a, E a⟩, hC.width, hC.sample, hE⟩

/-- The first irreducible polynomial of degree `r + 1`. -/
def firstModulus (r : ℕ) : Modulus (r + 1) :=
  ⟨(exists_isFirst (exists_irreducible_monicWith r)).choose, (exists_isFirst (exists_irreducible_monicWith r)).choose_spec.1⟩

/-- One choice of schemes for all sizes and all fields. -/
theorem exists_scheme : ∃ S : ∀ p : ℕ × Σ h, Moduli (h + 8), Scheme p.1 p.2.1, Scheme.Efficient enc S :=
  exists_schemes (fields := fun p => p.2.2) PTree.self.fst PTree.self.snd.fst PTree.self.snd.snd

/-- The scheme of height `h` over the given fields. Only the heights up to `N + 1` are used. -/
def schemeOver {N : ℕ} (fields : Moduli (N + 9)) (h : ℕ) : Scheme N h :=
  exists_scheme.choose ⟨N, h, fun r => if lt : r.val < N + 9 then fields ⟨r.val, lt⟩ else firstModulus r.val⟩

/-- Enough words for the layers, enough bits for a position, and then blocks of `2 J Λ` bits. -/
def Layout.of {N : ℕ} (S : ∀ h, Scheme N h) : Layout N where
  scheme := S
  J := ∑ h : Fin (N + 2), (S h.val).code.depth + 1
  Λ := ∑ h : Fin (N + 2), (S h.val).code.width + (N + 1)
  B := _
  depth_lt h le := Nat.lt_succ_of_le <| Finset.single_le_sum (f := fun h : Fin (N + 2) => (S h.val).code.depth)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨h, Nat.lt_succ_of_le le⟩)
  width_le h le := Nat.le_add_right_of_le <| Finset.single_le_sum (f := fun h : Fin (N + 2) => (S h.val).code.width)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨h, Nat.lt_succ_of_le le⟩)
  lt_slot := by omega
  slots_le := le_rfl

/-- The layout is efficient for any function that can be evaluated once the length of its blocks is known. -/
theorem Layout.efficient_of {fields : ∀ a, Moduli (N a + 9)} {G : ∀ a, Ω → Str (N a) → Str (of (schemeOver (fields a))).B}
    (hN : PTime e N) (hfields : PTime e fields)
    (hG : (PTime e fun a => (of (schemeOver (fields a))).B) → Evaluates e G K) :
    Efficient e (fun a => of (schemeOver (fields a))) G K := by
  have lt (p : Σ a, Fin (N a + 2)) (r : Fin (p.2.val + 8)) : r.val < N p.1 + 9 := by have := p.2.2; omega
  have restricted : PTime (ext e fun a => Fin (N a + 2)) fun p (r : Fin (p.2.val + 8)) => fields p.1 ⟨r.val, lt p r⟩ :=
    .lam (by ptime) (PTime.app (fun q : Σ p : Σ a, Fin (N a + 2), Fin (p.2.val + 8) => fields q.1.1)
      (fun q => ⟨q.2.val, lt q.1 q.2⟩) hfields.weaken.weaken (by ptime))
  have schemes : Scheme.Efficient (ext e fun a => Fin (N a + 2)) fun p => schemeOver (fields p.1) p.2.val :=
    exists_scheme.choose_spec.pull (fun p : Σ a, Fin (N a + 2) =>
      ⟨N p.1, p.2.val, fun r => if lt : r.val < N p.1 + 9 then fields p.1 ⟨r.val, lt⟩ else firstModulus r.val⟩)
      (PTree.node hN.weaken (PTree.node PTime.var (restricted.congr fun p => funext fun r => dite_eq_left (lt p r))))
  have hJ : PTime e fun a => (of (schemeOver (fields a))).J := by have := schemes.code.layers.depth; dsimp only [of]; ptime
  have hΛ : PTime e fun a => (of (schemeOver (fields a))).Λ := by have := schemes.code.layers.width; dsimp only [of]; ptime
  exact ⟨hJ, hΛ, schemes, hG (hΛ.mulNat ((PTime.const 2).mulNat hJ))⟩

/-- A procedure that is given fields can be run on the first ones, which NP questions find (Section 6.2). -/
theorem Computes.with_fields {β : Type} [Coded β] [Inhabited β] (f : ∀ a, Ω → Moduli (N a) → β) (hN : PTime e N)
    (hf : Computes (ext e fun a => Moduli (N a)) K.merlin fun p ω => f p.1 ω p.2) :
    Computes e K.merlin fun a ω => f a ω fun r => firstModulus r.val := by
  have found : Computes e K.merlin fun a _ (r : Fin (N a)) => ofList (N a) (List.ofFn (firstModulus r.val).1) := by
    have test : Decides (ext (ext e fun a => Fin (N a)) fun p => Str (p.2.val + 1)) K fun q _ => Irreducible (monicWith q.2) :=
      .of_pdec (by ptime)
    refine .table (by ptime) hN (((Computes.first (n := fun p : Σ a, Fin (N a) => p.2.val + 1)
      (fun _ _ g => Irreducible (monicWith g)) (by ptime) test).apply
      (fun p o => ofList (N p.1) (List.ofFn (o.getD fun _ => 0))) (by ptime)).congr fun p _ => ?_)
    rw [first_eq_some.2 (exists_isFirst (exists_irreducible_monicWith p.2.val)).choose_spec]
    rfl
  have cut (a) (r : Fin (N a)) :
      ofList (r.val + 1) (List.ofFn (ofList (N a) (List.ofFn (firstModulus r.val).1))) = (firstModulus r.val).1 :=
    funext fun i => (congrFun (ofList_ofFn (ofList (N a) _)) ⟨i.val, by omega⟩).trans (congrFun (ofList_ofFn _) i)
  refine found.bind (.branch (c := fun p => ∀ r, Irreducible (monicWith (ofList (r.val + 1) (List.ofFn (p.2 r)))))
    (by ptime [pdec_irreducible]) ?_
    (.of_ptime (.const default) fun p _ eq => (p.2 fun r => by rw [eq, cut]; exact (firstModulus _).2).elim))
  refine (hf.pull (fun p => ⟨p.1.1, fun r => ⟨ofList (r.val + 1) (List.ofFn (p.1.2 r)), p.2 r⟩⟩)
    (by ptree; exact PTime.subtypeMk (p := fun _ g => Irreducible (monicWith g)) (by ptime))).mono
    fun p ω y right eq => right.trans (congrArg _ (funext fun r => Subtype.ext ?_))
  dsimp only
  rw [eq, cut]

end RangeAvoidance
