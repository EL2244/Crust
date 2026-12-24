import LogDepthKeys.Circuits.Computes

/-! # Between sets of quantities and the circuits of the statements -/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

variable {X ι κ : Type} {n k s s' : ℕ} {d d' : ℝ} {B : GateSet}

/-- A function of bits, written with truth values. -/
def onBool (f : (ι → F2) → F2) (x : ι → Bool) : Bool := F2.toBool (f fun i => F2.ofBool (x i))

/-- A function of truth values, written with bits. -/
def onBits (f : (ι → Bool) → Bool) (x : ι → F2) : F2 := F2.ofBool (f fun i => F2.toBool (x i))

@[simp] theorem onBits_onBool (f : (ι → F2) → F2) : onBits (onBool f) = f := by
  funext x
  simp [onBits, onBool]

@[simp] theorem onBool_onBits (f : (ι → Bool) → Bool) : onBool (onBits f) = f := by
  funext x
  simp [onBits, onBool]

theorem run_eq (C : Circuit ι κ) (x : ι → F2) (j : κ) : run C x j = onBits (C.eval · j) x := rfl

variable [Fintype ι] [Fintype κ] {f : (ι → F2) → F2}

/-- `HasCircuit`, in the terms of the shared library. -/
theorem hasCircuit_iff :
    HasCircuit f s d B ↔ ∃ n, Fintype.card ι + n ≤ s ∧ InSizeDepth B (onBool f) n ⌊d⌋₊ := by
  constructor
  · rintro ⟨C, gates, size, depth, eval⟩
    obtain rfl : onBits (C.eval · ()) = f := funext eval
    exact ⟨C.size, size, C, gates, le_rfl, depth, by simp⟩
  · rintro ⟨n, hn, C, gates, size, depth, eval⟩
    exact ⟨C, gates, by omega, depth, fun x => by rw [run_eq, eval, onBits_onBool]⟩

namespace HasCircuit

theorem mono (h : HasCircuit f s d B) (hs : s ≤ s') (hd : d ≤ d') : HasCircuit f s' d' B :=
  let ⟨C, gates, size, depth, eval⟩ := h
  ⟨C, gates, size.trans hs, depth.mono (Nat.floor_le_floor hd), eval⟩

theorem card_le (h : HasCircuit f s d B) : Fintype.card ι ≤ s :=
  let ⟨_, _, size, _⟩ := h
  (Nat.le_add_right _ _).trans size

/-- Renaming the inputs. -/
theorem rename (h : HasCircuit f s d B) (e : ι ≃ κ) : HasCircuit (fun x : κ → F2 => f fun i => x (e i)) s d B :=
  let ⟨n, hn, h⟩ := hasCircuit_iff.1 h
  hasCircuit_iff.2 ⟨n, Fintype.card_congr e ▸ hn, h.rename e⟩

theorem circ (h : HasCircuit f s d) : Circ (coords ι) s ⌊d⌋₊ {f} := by
  classical
  obtain ⟨n, hn, h⟩ := hasCircuit_iff.1 h
  obtain ⟨V, hV, network⟩ := inSizeDepth_iff_network.1 h
  refine ⟨V.image onBits, card_image_le.trans (by omega), ?_⟩
  suffices ∀ k g, InNetwork .binary ↑V k g → Wire (formula 1) (coords ι) ↑(V.image onBits) k (onBits g) by
    simpa using this _ _ network
  intro k g hg
  induction hg with
  | input _ i => exact .input ⟨i, funext fun x => by simp [onBits]⟩
  | const _ b => exact .const _
  | @gate _ g args binary _ mem ih =>
    refine .gate (A := Set.range fun a => onBits (args a)) (mem_coe.2 (mem_image_of_mem _ mem)) ?_
      (Set.forall_mem_range.2 ih)
    exact (HasDepth.of_inSizeDepth (e := 0) (.gate binary) (a := fun x a => onBits (args a) x)
      (HasDepth.bit _)).congr fun x => by simp [onBits]

theorem hasDepth (h : HasCircuit f s d) : HasDepth (coords ι) ⌊d⌋₊ f := h.circ.hasDepth rfl

end HasCircuit

/-- A circuit from the bits of `t` to a quantity is a circuit for a function of `t`. -/
theorem Computes.exists_hasCircuit {t : X → ι → F2} {O : Set (X → F2)} (h : Circ (bitsOf t) n k O) {g : X → F2}
    (hg : g ∈ O) : ∃ E, HasCircuit E (Fintype.card ι + n) k ∧ ∀ x, E (t x) = g x := by
  classical
  obtain ⟨V, hV, wires⟩ := h
  let wire := Wire (formula 1) (bitsOf t) ↑V
  -- Level by level, each new gate is given a function of `t`.
  suffices lift : ∀ k, ∃ W : Finset ((ι → Bool) → Bool), #W ≤ #{g ∈ V | wire k g} ∧
      ∀ g, wire k g → ∃ G, InNetwork .binary ↑W k G ∧ ∀ x, onBits G (t x) = g x by
    obtain ⟨W, hW, lift⟩ := lift k
    obtain ⟨G, network, same⟩ := lift g (wires g hg)
    refine ⟨onBits G, hasCircuit_iff.2 ⟨n, le_rfl, ?_⟩, same⟩
    rw [onBool_onBits, Nat.floor_natCast]
    exact inSizeDepth_iff_network.2 ⟨W, hW.trans ((card_filter_le _ _).trans hV), network⟩
  intro k
  induction k with
  | zero =>
    refine ⟨∅, by simp, fun g hg => ?_⟩
    cases hg with
    | input hg =>
      obtain ⟨i, rfl⟩ := hg
      exact ⟨_, .input _ i, by simp [onBits]⟩
    | const c => exact ⟨_, .const _ (F2.toBool c), by simp [onBits]⟩
  | succ k ih =>
    obtain ⟨W, hW, lift⟩ := ih
    have step (g) (hg : wire (k + 1) g) (new : ¬wire k g) : ∃ G, g ∈ V ∧
        InNetwork .binary (insert G ↑W) (k + 1) G ∧ ∀ x, onBits G (t x) = g x := by
      cases hg with
      | input hg => exact absurd (.input hg) new
      | const c => exact absurd (.const c) new
      | @gate _ _ A mem hA args =>
        have low {a} (ha : HasDepth A 0 a) : wire k a := by
          cases ha with
          | input ha => exact args _ ha
          | const c => exact .const c
        cases hA with
        | input hg => exact absurd (args _ hg) new
        | const c => exact absurd (.const c) new
        | gate op ha hb =>
          obtain ⟨a, ha, ea⟩ := lift _ (low ha)
          obtain ⟨b, hb, eb⟩ := lift _ (low hb)
          refine ⟨fun x => F2.toBool (op (F2.ofBool (a x)) (F2.ofBool (b x))), mem, ?_, fun x => by
            simp [← ea, ← eb, onBits]⟩
          refine InNetwork.gate (g := ⟨2, fun y => F2.toBool (op (F2.ofBool (y 0)) (F2.ofBool (y 1)))⟩)
            (h := fun i : Fin 2 => if i = 0 then a else b) (le_refl 2) (fun i => ?_) (Set.mem_insert _ _)
          split_ifs
          exacts [ha.mono (Set.subset_insert _ _) le_rfl, hb.mono (Set.subset_insert _ _) le_rfl]
    choose! G mem network same using step
    have old : {g ∈ V | wire k g} ⊆ {g ∈ V | wire (k + 1) g} :=
      fun g hg => mem_filter.2 ⟨(mem_filter.1 hg).1, Wire.mono (mem_filter.1 hg).2 subset_rfl k.le_succ⟩
    refine ⟨({g ∈ V | wire (k + 1) g} \ {g ∈ V | wire k g}).image G ∪ W,
      (card_union_le _ _).trans ((Nat.add_le_add card_image_le hW).trans (card_sdiff_add_card_eq_card old).le),
      fun g hg => ?_⟩
    by_cases new : wire k g
    · obtain ⟨G, network, same⟩ := lift g new
      exact ⟨G, network.mono (coe_subset.2 subset_union_right) k.le_succ, same⟩
    · refine ⟨G g, (network g hg new).mono (Set.insert_subset ?_ (coe_subset.2 subset_union_right)) le_rfl,
        same g hg new⟩
      exact mem_coe.2 (mem_union_left _ (mem_image_of_mem G (by simp [mem g hg new, hg, new])))

theorem Computes.hasCircuit {O : Set ((ι → F2) → F2)} (h : Circ (coords ι) n k O) (hf : f ∈ O) :
    HasCircuit f (Fintype.card ι + n) k := by
  obtain ⟨E, hE, same⟩ := h.exists_hasCircuit hf
  exact (funext same : E = f) ▸ hE

theorem HasDepth.hasCircuit (h : HasDepth (coords ι) k f) : HasCircuit f (Fintype.card ι + 2 ^ k) k :=
  h.circ.hasCircuit rfl

theorem hasCircuitOfDepth_iff : HasCircuitOfDepth f d ↔ HasDepth (coords ι) ⌊d⌋₊ f := by
  refine ⟨fun ⟨_, h⟩ => h.hasDepth, fun h => ⟨Fintype.card ι + 2 ^ ⌊d⌋₊, ?_⟩⟩
  have := h.hasCircuit
  rwa [HasCircuit, Nat.floor_natCast] at this

end LogDepthKeys
