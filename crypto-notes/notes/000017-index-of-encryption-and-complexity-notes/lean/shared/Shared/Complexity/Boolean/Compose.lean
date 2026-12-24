import Shared.Complexity.Boolean.Network

/-! # Putting circuits together, with their size and depth -/

noncomputable section

namespace Complexity

variable {ι ι' κ κ' J : Type} {B B' : GateSet} {F F' : (ι → Bool) → κ → Bool} {f f' : (ι → Bool) → Bool}
  {s s' d d' : ℕ}

namespace MapInSizeDepth

theorem mono (h : MapInSizeDepth B F s d) (hs : s ≤ s') (hd : d ≤ d') : MapInSizeDepth B F s' d' :=
  let ⟨C, kinds, size, depth, eval⟩ := h
  ⟨C, kinds, size.trans hs, depth.mono hd, eval⟩

theorem mono_gates (h : MapInSizeDepth B F s d) (sub : ∀ g, B g → B' g) : MapInSizeDepth B' F s d :=
  let ⟨C, kinds, rest⟩ := h
  ⟨C, fun j => sub _ (kinds j), rest⟩

theorem congr (h : MapInSizeDepth B F s d) (eq : ∀ x k, F' x k = F x k) : MapInSizeDepth B F' s d :=
  (funext fun x => funext (eq x) : F' = F) ▸ h

/-- Copying inputs and constants takes no gates. -/
theorem wiring (w : κ → ι ⊕ Bool) : MapInSizeDepth B (fun x k => (w k).elim x id) s d :=
  mapInSizeDepth_iff_network.2 ⟨∅, Nat.zero_le _, fun k => by cases w k; exacts [.input _ _, .const _ _]⟩

/-- The outputs may be selected and repeated. -/
theorem reindex (h : MapInSizeDepth B F s d) (φ : κ' → κ) : MapInSizeDepth B (fun x k => F x (φ k)) s d :=
  let ⟨S, size, hS⟩ := mapInSizeDepth_iff_network.1 h
  mapInSizeDepth_iff_network.2 ⟨S, size, fun k => hS (φ k)⟩

theorem apply (h : MapInSizeDepth B F s d) (k : κ) : InSizeDepth B (fun x => F x k) s d := h.reindex fun _ => k

/-- One circuit after another. -/
theorem comp {G : (κ → Bool) → κ' → Bool} (hG : MapInSizeDepth B G s' d') (hF : MapInSizeDepth B F s d) :
    MapInSizeDepth B (fun x => G (F x)) (s + s') (d + d') := by
  classical
  obtain ⟨S, size, hS⟩ := mapInSizeDepth_iff_network.1 hF
  obtain ⟨T, size', hT⟩ := mapInSizeDepth_iff_network.1 hG
  exact mapInSizeDepth_iff_network.2 ⟨S ∪ T.image fun g x => g (F x),
    (Finset.card_union_le _ _).trans (Nat.add_le_add size (Finset.card_image_le.trans size')), fun k =>
    (hT k).subst (fun i => (hS i).mono (fun _ h => Finset.mem_union_left _ h) le_rfl) fun g hg =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)⟩

/-- Inputs are replaced by other inputs or by constants. -/
theorem subst (h : MapInSizeDepth B F s d) (w : ι → ι' ⊕ Bool) :
    MapInSizeDepth B (fun x => F fun i => (w i).elim x id) s d := by
  simpa using h.comp (wiring (s := 0) (d := 0) w)

theorem rename (h : MapInSizeDepth B F s d) (φ : ι → ι') : MapInSizeDepth B (fun x => F fun i => x (φ i)) s d :=
  h.subst fun i => .inl (φ i)

/-- Some inputs are fixed. -/
theorem restrict (h : MapInSizeDepth B F s d) (ρ : ι → Option Bool) :
    MapInSizeDepth B (fun x => F fun i => (ρ i).getD (x i)) s d :=
  (h.subst fun i => (ρ i).elim (.inl i) .inr).congr fun x k => congrArg (F · k) (funext fun i => by cases ρ i <;> rfl)

/-- A family of circuits side by side. -/
theorem sigma [Fintype J] {κ : J → Type} {F : ∀ j, (ι → Bool) → κ j → Bool} {s : J → ℕ}
    (h : ∀ j, MapInSizeDepth B (F j) (s j) d) : MapInSizeDepth B (fun x (p : Σ j, κ j) => F p.1 x p.2) (∑ j, s j) d := by
  classical
  choose S size hS using fun j => mapInSizeDepth_iff_network.1 (h j)
  exact mapInSizeDepth_iff_network.2 ⟨Finset.univ.biUnion S, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => size j),
    fun p => (hS p.1 p.2).mono (fun _ h => Finset.mem_biUnion.2 ⟨p.1, Finset.mem_univ _, h⟩) le_rfl⟩

theorem prod [Fintype J] {F : J → (ι → Bool) → κ → Bool} (h : ∀ j, MapInSizeDepth B (F j) s d) :
    MapInSizeDepth B (fun x (p : J × κ) => F p.1 x p.2) (Fintype.card J * s) d := by
  simpa using (sigma h).reindex fun p : J × κ => ⟨p.1, p.2⟩

/-- A circuit for each output. -/
theorem pi_sum [Fintype κ] {s : κ → ℕ} (h : ∀ k, InSizeDepth B (fun x => F x k) (s k) d) : MapInSizeDepth B F (∑ k, s k) d :=
  (sigma h).reindex fun k => ⟨k, ()⟩

theorem pi [Fintype κ] (h : ∀ k, InSizeDepth B (fun x => F x k) s d) : MapInSizeDepth B F (Fintype.card κ * s) d := by
  simpa using pi_sum h

/-- Two circuits side by side. -/
theorem sumElim {G : (ι → Bool) → κ' → Bool} (hF : MapInSizeDepth B F s d) (hG : MapInSizeDepth B G s' d) :
    MapInSizeDepth B (fun x => Sum.elim (F x) (G x)) (s + s') d := by
  classical
  obtain ⟨S, size, hS⟩ := mapInSizeDepth_iff_network.1 hF
  obtain ⟨T, size', hT⟩ := mapInSizeDepth_iff_network.1 hG
  refine mapInSizeDepth_iff_network.2 ⟨S ∪ T, (Finset.card_union_le _ _).trans (Nat.add_le_add size size'), ?_⟩
  rintro (k | k)
  exacts [(hS k).mono (fun _ h => Finset.mem_union_left _ h) le_rfl, (hT k).mono (fun _ h => Finset.mem_union_right _ h) le_rfl]

/-- A change of the gates: each gate of the kind `B` has a circuit over `B'`. -/
theorem change_gates (h : MapInSizeDepth B F s d) (sim : ∀ g, B g → InSizeDepth B' g.fn s' d') :
    MapInSizeDepth B' F (s * s') (d * d') := by
  obtain ⟨C, kinds, size, depth, rfl⟩ := h
  exact (C.replace_gates depth fun j => rename (sim _ (kinds j)) (C.arg j)).mono (Nat.mul_le_mul_right _ size) le_rfl

theorem size (h : MapInSizeDepth B F s d) : MapInSize B F s :=
  let ⟨C, kinds, size, _, eval⟩ := h
  ⟨C, kinds, size, eval⟩

end MapInSizeDepth

namespace InSizeDepth

theorem mono (h : InSizeDepth B f s d) (hs : s ≤ s') (hd : d ≤ d') : InSizeDepth B f s' d' := MapInSizeDepth.mono h hs hd
theorem mono_gates (h : InSizeDepth B f s d) (sub : ∀ g, B g → B' g) : InSizeDepth B' f s d := MapInSizeDepth.mono_gates h sub
theorem congr (h : InSizeDepth B f s d) (eq : ∀ x, f' x = f x) : InSizeDepth B f' s d := (funext eq : f' = f) ▸ h
theorem input (i : ι) : InSizeDepth B (fun x => x i) s d := MapInSizeDepth.wiring fun _ => .inl i
theorem const (b : Bool) : InSizeDepth B (fun _ : ι → Bool => b) s d := MapInSizeDepth.wiring fun _ => .inr b
theorem comp {g : (κ → Bool) → Bool} (hg : InSizeDepth B g s' d') (hF : MapInSizeDepth B F s d) :
    InSizeDepth B (fun x => g (F x)) (s + s') (d + d') := MapInSizeDepth.comp hg hF
theorem subst (h : InSizeDepth B f s d) (w : ι → ι' ⊕ Bool) : InSizeDepth B (fun x => f fun i => (w i).elim x id) s d :=
  MapInSizeDepth.subst h w
theorem rename (h : InSizeDepth B f s d) (φ : ι → ι') : InSizeDepth B (fun x => f fun i => x (φ i)) s d :=
  MapInSizeDepth.rename h φ
theorem restrict (h : InSizeDepth B f s d) (ρ : ι → Option Bool) : InSizeDepth B (fun x => f fun i => (ρ i).getD (x i)) s d :=
  MapInSizeDepth.restrict h ρ
theorem change_gates (h : InSizeDepth B f s d) (sim : ∀ g, B g → InSizeDepth B' g.fn s' d') :
    InSizeDepth B' f (s * s') (d * d') := MapInSizeDepth.change_gates h sim
theorem size (h : InSizeDepth B f s d) : InSize B f s := MapInSizeDepth.size h

/-- A single gate. -/
theorem gate {g : Gate} (hg : B g) : InSizeDepth B g.fn 1 1 :=
  inSizeDepth_iff_network.2 ⟨{g.fn}, by simp, .gate (h := fun a x => x a) hg (.input 0) (by simp)⟩

end InSizeDepth

/-! ## Size alone -/

namespace MapInSize

/-- The depth is at most the size. -/
theorem depth (h : MapInSize B F s) : MapInSizeDepth B F s s :=
  let ⟨C, kinds, size, eval⟩ := h
  ⟨C, kinds, size, C.depthAtMost_size.mono size, eval⟩

theorem mono (h : MapInSize B F s) (le : s ≤ s') : MapInSize B F s' := (h.depth.mono le le).size
theorem mono_gates (h : MapInSize B F s) (sub : ∀ g, B g → B' g) : MapInSize B' F s := (h.depth.mono_gates sub).size
theorem congr (h : MapInSize B F s) (eq : ∀ x k, F' x k = F x k) : MapInSize B F' s := (h.depth.congr eq).size
theorem wiring (w : κ → ι ⊕ Bool) : MapInSize B (fun x k => (w k).elim x id) s := (MapInSizeDepth.wiring (d := 0) w).size
theorem reindex (h : MapInSize B F s) (φ : κ' → κ) : MapInSize B (fun x k => F x (φ k)) s := (h.depth.reindex φ).size
theorem apply (h : MapInSize B F s) (k : κ) : InSize B (fun x => F x k) s := h.reindex fun _ => k
theorem comp {G : (κ → Bool) → κ' → Bool} (hG : MapInSize B G s') (hF : MapInSize B F s) :
    MapInSize B (fun x => G (F x)) (s + s') := (hG.depth.comp hF.depth).size
theorem subst (h : MapInSize B F s) (w : ι → ι' ⊕ Bool) : MapInSize B (fun x => F fun i => (w i).elim x id) s :=
  (h.depth.subst w).size
theorem rename (h : MapInSize B F s) (φ : ι → ι') : MapInSize B (fun x => F fun i => x (φ i)) s := (h.depth.rename φ).size
theorem prod [Fintype J] {F : J → (ι → Bool) → κ → Bool} (h : ∀ j, MapInSize B (F j) s) :
    MapInSize B (fun x (p : J × κ) => F p.1 x p.2) (Fintype.card J * s) := (MapInSizeDepth.prod fun j => (h j).depth).size
theorem pi [Fintype κ] (h : ∀ k, InSize B (fun x => F x k) s) : MapInSize B F (Fintype.card κ * s) :=
  (MapInSizeDepth.pi fun k => depth (h k)).size
theorem sumElim {G : (ι → Bool) → κ' → Bool} (hF : MapInSize B F s) (hG : MapInSize B G s') :
    MapInSize B (fun x => Sum.elim (F x) (G x)) (s + s') :=
  ((hF.depth.mono le_rfl (le_max_left s s')).sumElim (hG.depth.mono le_rfl (le_max_right s s'))).size
theorem change_gates (h : MapInSize B F s) (sim : ∀ g, B g → InSize B' g.fn s') : MapInSize B' F (s * s') :=
  (h.depth.change_gates fun g hg => depth (sim g hg)).size

end MapInSize

namespace InSize

theorem depth (h : InSize B f s) : InSizeDepth B f s s := MapInSize.depth h
theorem mono (h : InSize B f s) (le : s ≤ s') : InSize B f s' := MapInSize.mono h le
theorem congr (h : InSize B f s) (eq : ∀ x, f' x = f x) : InSize B f' s := (h.depth.congr eq).size
theorem input (i : ι) : InSize B (fun x => x i) s := MapInSize.wiring fun _ => .inl i
theorem const (b : Bool) : InSize B (fun _ : ι → Bool => b) s := MapInSize.wiring fun _ => .inr b
theorem comp {g : (κ → Bool) → Bool} (hg : InSize B g s') (hF : MapInSize B F s) : InSize B (fun x => g (F x)) (s + s') :=
  MapInSize.comp hg hF
theorem subst (h : InSize B f s) (w : ι → ι' ⊕ Bool) : InSize B (fun x => f fun i => (w i).elim x id) s := MapInSize.subst h w
theorem rename (h : InSize B f s) (φ : ι → ι') : InSize B (fun x => f fun i => x (φ i)) s := MapInSize.rename h φ

end InSize

end Complexity
