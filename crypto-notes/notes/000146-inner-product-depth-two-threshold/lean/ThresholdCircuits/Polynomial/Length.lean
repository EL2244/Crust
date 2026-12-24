import ThresholdCircuits.Polynomial.Mixed
import ThresholdCircuits.Networks.Plane

/-!
# The length of a tensor

Three ways to draw an integer tensor in the plane: with one node, with two nodes and a wire between them, and as a
coefficient of a power, where the end points first agree on which copies are which.
-/

noncomputable section

namespace ThresholdCircuits.Auxiliary

open Finset

variable {ι ι' : Type} {loc : ι → Plane} {L L' : ℝ} {T T' : (ι → Bool) → ℤ}

/-- `T` is the value of a network of length at most `L`, whose leg `i` is at the point `loc i`. -/
def HasLength (loc : ι → Plane) (L : ℝ) (T : (ι → Bool) → ℤ) : Prop := ∃ S y H, Drawing S loc y H T ∧ len dist y ≤ L

namespace HasLength

theorem mono (h : HasLength loc L T) (le : L ≤ L') : HasLength loc L' T :=
  let ⟨S, y, H, drawing, short⟩ := h; ⟨S, y, H, drawing, short.trans le⟩

theorem congr (h : HasLength loc L T) (e : ∀ x, T' x = T x) : HasLength loc L T' := (funext e : T' = T) ▸ h

theorem rename {loc' : ι' → Plane} (h : HasLength loc L T) (ρ : ι → ι') (hρ : ∀ i, loc' (ρ i) = loc i) :
    HasLength loc' L fun x => T fun i => x (ρ i) :=
  let ⟨S, y, H, drawing, short⟩ := h; ⟨S, y, H, drawing.rename ρ hρ, short⟩

theorem prod {α : Type} [Fintype α] {L : α → ℝ} {T : α → (ι → Bool) → ℤ} (h : ∀ a, HasLength loc (L a) (T a)) :
    HasLength loc (∑ a, L a) fun x => ∏ a, T a x := by
  classical
  choose S y H drawing short using h
  exact ⟨univ.biUnion S, _, _, .prod (H := univ.sup H) fun a =>
    (drawing a).mono (subset_biUnion_of_mem S (mem_univ a)) le_rfl (le_sup (mem_univ a)),
    (len_sum ..).trans_le (sum_le_sum fun a _ => short a)⟩

variable [Fintype ι]

/-- **Two nodes.** A sum of `2 ^ bits` products needs only its index to pass between the points `p` and `q`. -/
theorem of_products (p q : Plane) (side : ι → Bool) {r bits : ℕ} (hr : r ≤ 2 ^ bits) {f g : Fin r → (ι → Bool) → ℤ}
    (hf : ∀ s, DependsOn (f s) {i | side i = true}) (hg : ∀ s, DependsOn (g s) {i | side i = false}) :
    HasLength loc (∑ i, dist (loc i) (if side i then p else q) + bits * dist p q) fun x => ∑ s, f s x * g s x := by
  classical
  let pad (f : Fin r → (ι → Bool) → ℤ) (s : Fin (2 ^ bits)) (x) := if h : s.1 < r then f ⟨s, h⟩ x else 0
  have reads {f : Fin r → (ι → Bool) → ℤ} {P Q : Set ι} (hf : ∀ s, DependsOn (f s) P) (le : P ⊆ Q) (s) :
      DependsOn (pad f s) Q := fun x x' same => by simp only [pad, fun s => (hf s).mono le same]
  obtain ⟨c, net⟩ := Net.of_rank (loc := fun i => if side i then p else q) (p := p) (q := q) (pad f) (pad g)
    (reads hf fun i hi => by simp [hi.out]) (reads hg fun i hi => by simp [hi.out])
  have moved := (net.mono (S' := {p, q} ∪ univ.image loc) subset_union_left le_rfl le_rfl).move_legs (loc := loc)
    (fun i => by simp) fun i => by cases side i <;> simp
  refine congr ⟨_, _, _, ⟨_, moved, le_rfl⟩, by simp [loadOf]⟩ fun x => ?_
  refine Fintype.sum_of_injective (Fin.castLE hr) (Fin.castLE_injective hr) _ _ (fun s hs => ?_) fun s => by simp [pad]
  have : ¬s.1 < r := fun h => hs ⟨⟨s, h⟩, rfl⟩
  simp [pad, this]

/-- **One node.** Any tensor can be drawn by leading all its legs to one point. -/
theorem star (p : Plane) (T : (ι → Bool) → ℤ) : HasLength loc (∑ i, dist (loc i) p) T := by
  simpa using of_products (loc := loc) p p (fun _ => true) (r := 1) (bits := 0) le_rfl (f := fun _ => T)
    (g := fun _ _ => 1) (fun _ x x' same => congrArg T (funext fun i => same i rfl)) fun _ _ _ _ => rfl

/-- **A coefficient of a power.** Each of the `j` copies of `B` contributes its saving. It takes `N` bits along the tree
`τ` to say which copies these are. -/
theorem mixed [DecidableEq ι] {A B : (ι → Bool) → ℤ} {saving : ℝ} {τ : Load Plane} {S : Finset Plane} {N j : ℕ}
    (hA : HasLength loc L A) (hB : HasLength loc (L - saving) B) (tree : Spans τ S) (ends : ∀ i, loc i ∈ S)
    (hj : j ≤ N) : HasLength (fun p : Fin N × ι => loc p.2) (N * len dist τ + (N * L - j * saving))
      fun x => mixed N j A B fun i l => x (i, l) := by
  obtain ⟨t, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (hj.trans (Fintype.card_fin N).ge)
  let b₀ (i : Fin N) : Bool := i ∈ t
  let G (b : Bits N) (x : Fin N × ι → Bool) : ℤ := ∏ i, if b i then B fun l => x (i, l) else A fun l => x (i, l)
  have one : HasLength (fun p : Fin N × ι => loc p.2) (∑ i, (L - if b₀ i then saving else 0)) (G b₀) :=
    prod fun i => by
      split_ifs
      exacts [hB.rename (i, ·) fun _ => rfl, (hA.rename (i, ·) fun _ => rfl).mono (sub_zero L).ge]
  obtain ⟨S', y, H, drawing, short⟩ := one
  have all := (drawing.mono (S' := S ∪ S') subset_union_right le_rfl le_rfl).sum_orders (G := G) (ℓ := N)
    (fun π b x => π.prod_comp fun i => if b i then B fun l => x (i, l) else A fun l => x (i, l))
    tree subset_union_left ends ((card_le_univ _).trans (by simp))
  refine congr ⟨_, _, _, all, by simpa [b₀, sum_sub_distrib] using short⟩ fun x =>
    sum_congr (filter_congr fun b _ => ?_) fun _ _ => rfl
  have total (b : Bits N) : histogram b true + histogram b false = N := by
    simpa [histogram] using card_filter_add_card_filter_not (s := univ) fun i => b i = true
  have count : histogram b₀ true = #t := by simp [histogram, b₀]
  rw [funext_iff, Bool.forall_bool]
  change histogram b true = #t ↔ _
  have := total b
  have := total b₀
  omega

end HasLength

end ThresholdCircuits.Auxiliary
