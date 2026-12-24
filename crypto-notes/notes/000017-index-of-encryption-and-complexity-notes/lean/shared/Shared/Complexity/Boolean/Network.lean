import Shared.Complexity.Boolean.Basic

/-!
# Circuits as sets of functions

A circuit can be described by the set of functions that its gates compute. In this description circuits are put side by
side by taking a union, and shared gates are counted once.
-/

noncomputable section

namespace Complexity

variable {ι ι' κ : Type} {B B' : GateSet} {S T : Set ((ι → Bool) → Bool)} {f : (ι → Bool) → Bool} {s d e : ℕ}

/-- `f` is obtained from the inputs and the constants by at most `d` levels of gates of the kind `B`, and every one of
these gates computes a function in `S`. -/
inductive InNetwork (B : GateSet) (S : Set ((ι → Bool) → Bool)) : ℕ → ((ι → Bool) → Bool) → Prop
  | input (d : ℕ) (i : ι) : InNetwork B S d fun x => x i
  | const (d : ℕ) (b : Bool) : InNetwork B S d fun _ => b
  | gate {d : ℕ} {g : Gate} {h : Fin g.arity → (ι → Bool) → Bool} : B g → (∀ a, InNetwork B S d (h a)) →
      (fun x => g.fn fun a => h a x) ∈ S → InNetwork B S (d + 1) fun x => g.fn fun a => h a x

theorem InNetwork.mono (h : InNetwork B S d f) (sub : S ⊆ T) (le : d ≤ e) : InNetwork B T e f := by
  induction h generalizing e with
  | input _ i => exact .input e i
  | const _ b => exact .const e b
  | gate hg _ mem ih =>
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    exact .gate hg (fun a => ih a (by omega)) (sub mem)

/-- Functions of another network are substituted for the inputs. -/
theorem InNetwork.subst {T : Set ((ι' → Bool) → Bool)} {G : (ι' → Bool) → ι → Bool} (h : InNetwork B S d f)
    (hG : ∀ i, InNetwork B T e fun x => G x i) (sub : ∀ g ∈ S, (fun x => g (G x)) ∈ T) :
    InNetwork B T (e + d) fun x => f (G x) := by
  induction h with
  | input _ i => exact (hG i).mono subset_rfl (Nat.le_add_right ..)
  | const _ b => exact .const _ b
  | gate hg _ mem ih => exact .gate hg ih (sub _ mem)

/-- Size and depth, in terms of the set of functions that the gates compute. -/
theorem mapInSizeDepth_iff_network {F : (ι → Bool) → κ → Bool} : MapInSizeDepth B F s d ↔
    ∃ S : Finset ((ι → Bool) → Bool), S.card ≤ s ∧ ∀ k, InNetwork B ↑S d fun x => F x k := by
  classical
  constructor
  · rintro ⟨C, kinds, size, depth, rfl⟩
    refine ⟨Finset.univ.image fun j x => C.value x j, Finset.card_image_le.trans (by simpa using size), fun k => ?_⟩
    simp only [Circuit.eval_eq]
    refine depth.induction (P := fun h w => InNetwork B _ h fun x => C.wire x w) .input .const (fun h j ih => ?_) _
    have eq : (fun x => C.wire x (.gate j)) = _ := funext fun x => C.value_eq x j
    rw [eq]
    exact .gate (kinds j) ih (Finset.mem_image.2 ⟨j, Finset.mem_univ j, eq⟩)
  · rintro ⟨S, size, hF⟩
    -- Keep the functions of `S` that need a gate, and give each a gate at the least depth possible.
    let U := S.filter fun f => ∃ h, InNetwork B ↑S (h + 1) f ∧ ¬InNetwork B ↑S h f ∧ h < d
    choose level top least lt using fun v : U => (Finset.mem_filter.1 v.2).2
    have name {h f} (hf : InNetwork B ↑S h f) (le : h ≤ d) : ∃ w : ι ⊕ Bool ⊕ U,
        (∀ x, f x = w.elim x (Sum.elim id fun v => v.1 x)) ∧ ∀ u, w = .inr (.inr u) → level u < h := by
      induction h generalizing f with
      | zero => cases hf with
        | input _ i => exact ⟨.inl i, fun _ => rfl, nofun⟩
        | const _ b => exact ⟨.inr (.inl b), fun _ => rfl, nofun⟩
      | succ h ih =>
        by_cases low : InNetwork B ↑S h f
        · obtain ⟨w, eq, hw⟩ := ih low (by omega)
          exact ⟨w, eq, fun u e => Nat.lt_succ_of_lt (hw u e)⟩
        have mem : f ∈ S := by
          cases hf with
          | input _ i => exact absurd (.input h i) low
          | const _ b => exact absurd (.const h b) low
          | gate _ _ mem => exact mem
        refine ⟨.inr (.inr ⟨f, Finset.mem_filter.2 ⟨mem, h, hf, low, le⟩⟩), fun _ => rfl, fun u e => ?_⟩
        cases e
        exact not_le.1 fun ge => least _ (hf.mono subset_rfl ge)
    have gates (v : U) : ∃ (g : Gate) (arg : Fin g.arity → ι ⊕ Bool ⊕ U), B g ∧
        (∀ a u, arg a = .inr (.inr u) → level u < level v) ∧
        ∀ x, v.1 x = g.fn fun a => (arg a).elim x (Sum.elim id fun v => v.1 x) := by
      have hf := top v
      have low := least v
      generalize v.1 = f at hf low
      cases hf with
      | input _ i => exact absurd (.input _ i) low
      | const _ b => exact absurd (.const _ b) low
      | @gate _ g _ hg args _ =>
        choose w eq hw using fun a => name (args a) (lt v).le
        exact ⟨g, w, hg, hw, fun x => congrArg _ (funext fun a => eq a x)⟩
    choose gate arg kinds below eq using gates
    choose out hout _ using fun k => name (hF k) le_rfl
    obtain ⟨C, e, card, same, -, depth, eval⟩ :=
      Circuit.exists_of_graph gate arg out level below (fun x v => v.1 x) fun x v => eq v x
    refine ⟨C, fun j => same j ▸ kinds _, ?_, depth d lt, eval.trans (funext fun x => funext fun k => (hout k x).symm)⟩
    rw [card, Fintype.card_coe]
    exact (Finset.card_filter_le _ _).trans size

theorem inSizeDepth_iff_network : InSizeDepth B f s d ↔
    ∃ S : Finset ((ι → Bool) → Bool), S.card ≤ s ∧ InNetwork B ↑S d f :=
  mapInSizeDepth_iff_network.trans (exists_congr fun _ => and_congr_right fun _ => ⟨fun h => h (), fun h _ => h⟩)

/-- Induction on the depth, for a claim `P h f` about the functions of depth at most `h`. -/
theorem InSizeDepth.induction (hf : InSizeDepth B f s d) {P : ℕ → ((ι → Bool) → Bool) → Prop}
    (input : ∀ h i, P h fun x => x i) (const : ∀ h b, P h fun _ => b)
    (gate : ∀ h (g : Gate) (u : Fin g.arity → (ι → Bool) → Bool), B g → (∀ a, P h (u a)) →
      P (h + 1) fun x => g.fn fun a => u a x) : P d f := by
  obtain ⟨S, -, h⟩ := inSizeDepth_iff_network.1 hf
  clear hf
  induction h with
  | input h i => exact input h i
  | const h b => exact const h b
  | gate hg _ _ ih => exact gate _ _ _ hg ih

/-- Every gate of a circuit is replaced by a circuit over other gates. The replacement is a function of the wires of
the circuit, so that an argument that is repeated costs nothing. -/
theorem Circuit.replace_gates (C : Circuit ι κ) (depth : C.DepthAtMost d)
    (h : ∀ j, InSizeDepth B' (fun y : Source ι C.size → Bool => (C.gate j).fn fun a => y (C.arg j a)) s e) :
    MapInSizeDepth B' C.eval (C.size * s) (d * e) := by
  classical
  choose S size hS using fun j => inSizeDepth_iff_network.1 (h j)
  let G (j : Fin C.size) (x : ι → Bool) (w : Source ι C.size) : Bool := if ∃ a, C.arg j a = w then C.wire x w else false
  refine mapInSizeDepth_iff_network.2 ⟨Finset.univ.biUnion fun j => (S j).image fun g x => g (G j x), ?_, fun k => ?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ => Finset.card_image_le.trans (size j)).trans (by simp))
  simp only [Circuit.eval_eq]
  refine depth.induction (P := fun h w => InNetwork B' _ (h * e) fun x => C.wire x w) (fun _ => .input _)
    (fun _ => .const _) (fun h j ih => ?_) _
  have eq : (fun x => C.wire x (.gate j)) = fun x => (C.gate j).fn fun a => G j x (C.arg j a) :=
    funext fun x => (C.value_eq x j).trans (congrArg _ (funext fun a => (ite_eq_left ⟨a, rfl⟩).symm))
  rw [eq, Nat.succ_mul]
  refine (hS j).subst (G := G j) (fun w => ?_) fun g hg =>
    Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hg⟩
  by_cases used : ∃ a, C.arg j a = w
  · simp only [G, ite_eq_left used]
    exact used.elim fun a e => e ▸ ih a
  · simp only [G, ite_eq_right used]
    exact .const _ _

end Complexity
