import ShiftConjugacy.Obstruction.Recodings
/-!
# The sign-gyration number of a step between graphs

A path in GH alternates between edges of G and edges of H. Pairing them up in the other way gives a path in HG, and this
is the conjugacy of the step GH → HG. Its number satisfies the triangle identity, and depends only on how many edges
join any two vertices. Both facts hold because renaming edges has number 0.
-/
namespace ShiftConjugacy.SignGyration
open Finset SymbolicDynamics.FullShift
variable {E F K E' F' : Type} [Edges E] [Edges F] [Edges K] [Edges E'] [Edges F']

/-! ## The product of two graphs -/

/-- An edge followed by another is an edge. -/
instance : Edges (E × F) where
  src p := src p.1
  tgt p := tgt p.2
  name p := Nat.pair (Nat.pair (tgt p.1) (name p.1)) (Nat.pair (src p.2) (name p.2))
  ext hs ht h := by
    simp only [Nat.pair_eq_pair] at h
    exact Prod.ext (Edges.ext hs h.1.1 h.1.2) (Edges.ext h.2.1 ht h.2.2)
  nonempty := Edges.nonempty.map2 Prod.mk Edges.nonempty

/-- The graph GH. -/
def concat (G : Finset E) (H : Finset F) : Finset (E × F) := (G ×ˢ H).filter fun p => tgt p.1 = src p.2

variable {G : Finset E} {H : Finset F} {J : Finset K} {G' : Finset E'} {H' : Finset F'} {k : ℕ}

theorem mem_concat {p : E × F} : p ∈ concat G H ↔ p.1 ∈ G ∧ p.2 ∈ H ∧ tgt p.1 = src p.2 := by
  rw [concat, mem_filter, mem_product, and_assoc]

/-! ## The triangle identity -/

/-- The conjugacy of a step joins the second half of each edge to the first half of the next. -/
def regroup (x : ℤ → E × F) : ℤ → F × E := fun s => ((x s).2, (x (s + 1)).1)

theorem IsPath.regroup {x : ℤ → E × F} (h : IsPath (concat G H) x) : IsPath (concat H G) (regroup x) := fun s =>
  ⟨mem_concat.2 ⟨(mem_concat.1 (h s).1).2.1, (mem_concat.1 (h (s + 1)).1).1, (h s).2⟩, (mem_concat.1 (h (s + 1)).1).2.2⟩

theorem recodes_regroup (G : Finset E) (H : Finset F) : Recodes (concat G H) (concat H G) regroup := by
  have twice {E F : Type} (x : ℤ → E × F) : regroup (regroup x) = shift 1 x := funext fun s => congrArg x (add_comm s 1)
  refine ⟨fun i x => funext fun s => by simp only [regroup, shift_apply, add_assoc], fun _ h => IsPath.regroup h,
    fun x _ y _ e => ?_, fun y hy => ⟨_, (IsPath.shift hy (-1)).regroup, ?_⟩⟩
  · rw [← shift_inj (i := 1), ← twice, e, twice]
  · rw [twice, ← shift_add, neg_add_cancel, shift_zero]

/-- The sign-gyration number modulo k of the step GH → HG. -/
noncomputable def graphClass (k : ℕ) (G : Finset E) (H : Finset F) : ZMod k := recodingClass k (concat G H) regroup

theorem renames_assoc (G : Finset E) (H : Finset F) (J : Finset K) :
    Renames (concat (concat G H) J) (concat G (concat H J)) (Equiv.prodAssoc E F K) :=
  ⟨Equiv.bijOn _ fun p => by
    simp only [mem_coe, mem_concat]
    exact ⟨fun ⟨a, ⟨b, c, d⟩, e⟩ => ⟨⟨a, b, e⟩, c, d⟩, fun ⟨⟨a, b, e⟩, c, d⟩ => ⟨a, ⟨b, c, d⟩, e⟩⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- **The triangle identity.** Moving GH to the end of GHJ is the same as moving G and then H, up to the names of the
edges: (GH)J → G(HJ) → (HJ)G → H(JG) → (JG)H → J(GH). -/
theorem graphClass_triangle (G : Finset E) (H : Finset F) (J : Finset K) :
    graphClass k (concat G H) J = graphClass k G (concat H J) + graphClass k H (concat J G) := by
  have rename₁ := renames_assoc G H J
  have rename₂ := renames_assoc H J G
  have rename₃ := renames_assoc J G H
  have moveG := rename₁.recodes.comp (recodes_regroup G (concat H J))
  have moveH := rename₂.recodes.comp (recodes_regroup H (concat J G))
  have total := (moveG.comp moveH).class_comp (k := k) rename₃.recodes
  rwa [moveG.class_comp moveH, rename₁.recodes.class_comp (recodes_regroup ..),
    rename₂.recodes.class_comp (recodes_regroup ..), rename₁.class_eq_zero, rename₂.class_eq_zero,
    rename₃.class_eq_zero, zero_add, zero_add, add_zero] at total

/-! ## Only the numbers of edges matter -/

variable {φ : E → E'} {ψ : F → F'}

theorem Renames.concat (r : Renames G G' φ) (r' : Renames H H' ψ) :
    Renames (concat G H) (concat G' H') (Prod.map φ ψ) := by
  refine ⟨⟨fun p hp => ?_, fun p hp q hq e => ?_, ?_⟩, fun hp => ?_⟩
  · obtain ⟨a, b, e⟩ := mem_concat.1 hp
    exact mem_concat.2 ⟨r.bij.mapsTo a, r'.bij.mapsTo b, (r.parallel a).2.trans (e.trans (r'.parallel b).1.symm)⟩
  · exact Prod.ext (r.bij.injOn (mem_concat.1 hp).1 (mem_concat.1 hq).1 (congrArg Prod.fst e))
      (r'.bij.injOn (mem_concat.1 hp).2.1 (mem_concat.1 hq).2.1 (congrArg Prod.snd e))
  · rintro ⟨e', f'⟩ hp
    obtain ⟨a, b, h⟩ := mem_concat.1 hp
    obtain ⟨e, he, rfl : φ e = e'⟩ := r.bij.surjOn a
    obtain ⟨f, hf, rfl : ψ f = f'⟩ := r'.bij.surjOn b
    exact ⟨(e, f), mem_concat.2 ⟨he, hf, (r.parallel he).2.symm.trans (h.trans (r'.parallel hf).1)⟩, rfl⟩
  · exact ⟨(r.parallel (mem_concat.1 hp).1).1, (r'.parallel (mem_concat.1 hp).2.1).2⟩

/-- The two graphs have the same number of edges between any two vertices, so any function of the ends has the same
sum. -/
def SameCounts (G : Finset E) (G' : Finset E') : Prop :=
  ∀ f : ℕ → ℕ → ℕ, ∑ e ∈ G, f (src e) (tgt e) = ∑ e ∈ G', f (src e) (tgt e)

/-- Match the edges between each pair of vertices. -/
theorem SameCounts.exists_renames (h : SameCounts G G') : ∃ φ, Renames G G' φ := by
  classical
  have parallel (c : ℕ × ℕ) : {e : G // (src e.1, tgt e.1) = c} ≃ {e : G' // (src e.1, tgt e.1) = c} :=
    Fintype.equivOfCardEq <| by
      simpa only [Fintype.card_subtype, card_filter, ← sum_coe_sort G, ← sum_coe_sort G'] using
        h fun a b => if (a, b) = c then 1 else 0
  let ψ := Equiv.ofFiberEquiv parallel
  obtain ⟨φ, hφ⟩ : ∃ φ : E → E', ∀ e (he : e ∈ G), φ e = ψ ⟨e, he⟩ :=
    ⟨fun e => if he : e ∈ G then ψ ⟨e, he⟩ else Edges.nonempty.some, fun _ he => dite_eq_left he⟩
  refine ⟨φ, ⟨fun e he => hφ e he ▸ (ψ _).2, fun e he f hf same => ?_, fun e he => ?_⟩, fun he => ?_⟩
  · simpa [hφ e he, hφ f hf] using same
  · exact ⟨_, (ψ.symm ⟨e, he⟩).2, by simp [hφ]⟩
  · rw [hφ _ he]; exact Prod.ext_iff.1 (Equiv.ofFiberEquiv_map parallel _)

/-- Renaming and then regrouping is the same as regrouping and then renaming. -/
theorem graphClass_congr (hG : SameCounts G G') (hH : SameCounts H H') : graphClass k G H = graphClass k G' H' := by
  obtain ⟨φ, r⟩ := hG.exists_renames
  obtain ⟨ψ, r'⟩ := hH.exists_renames
  have one := (recodes_regroup G H).class_comp (k := k) (r'.concat r).recodes
  have other := (r.concat r').recodes.class_comp (k := k) (recodes_regroup G' H')
  rw [(r'.concat r).class_eq_zero, add_zero] at one
  rw [(r.concat r').class_eq_zero, zero_add] at other
  exact one.symm.trans other

end ShiftConjugacy.SignGyration
