import VrfRefine.AsconRing.Proof.Grind
/-! # The model's routines at fixed tables -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open Vrf.Vole (val)
variable {T : Tables} {σ : BitVec 256} {c : G.Chal} {ν : ℕ → BitVec 128}

theorem mem_halves (x : Leaf) : x ∈ (heap 2).leaves ++ (heap 3).leaves := formed.2.1 x
theorem regrow_val (ha : (opened c).length ≤ 106) (k : ∀ q ∈ opened c, Kids T.g (expandAt σ) ν q) :
    ∃ s, val T.g (W.ops.T.regrow σ c ((opened c).map ν)) = some s ∧ ∀ i j, j ≠ Gadget.part c i → s i j = ν (spotOf ⟨i, j⟩) := by
  have h2 := val_regrow (hid := hides c) (p := 2) (by omega) (by omega) ((spots (hides c) (heap 3)).map ν)
    fun q h => k q (List.mem_append_left _ h)
  have h3 := val_regrow (hid := hides c) (p := 3) (by omega) (by omega) [] fun q h => k q (List.mem_append_right _ h)
  rw [List.append_nil] at h3
  rw [← List.map_append] at h2
  simp only [Whole.ops, wholeOps, Vrf.Vole.hashed, wholeTree]
  rw [if_neg (by simpa using ha), val_bind]
  erw [h2]
  dsimp only
  rw [val_bind]
  erw [h3]
  refine ⟨_, if_pos rfl, fun i j h => ?_⟩
  rw [← List.map_append, ← List.filter_append, lookup_map _ (List.mem_filter.2 ⟨mem_halves _, by simpa using h⟩)]; rfl
theorem grow_val {a b} (ha : ν 2 = a) (hb : ν 3 = b) (k2 : Kids T.g (expandAt σ) ν 2) (k3 : Kids T.g (expandAt σ) ν 3) (δ) :
    val T.g (W.ops.T.grow σ (a, b) δ) = fun i j => ν (spotOf ⟨i, j⟩) := by
  subst ha hb
  have h2 := val_grow (p := 2) (by omega) (by omega) k2
  have h3 := val_grow (p := 3) (by omega) (by omega) k3
  simp only [Whole.ops, wholeOps, Vrf.Vole.hashed, wholeTree, val_bind, val_pure]
  erw [h2, h3]
  funext i j
  rw [← List.map_append, lookup_map _ (mem_halves _)]; rfl
theorem reveal_val {a b} (ha : ν 2 = a) (hb : ν 3 = b) (k2 : Kids T.g (expandAt σ) ν 2) (k3 : Kids T.g (expandAt σ) ν 3) (δ c) :
    val T.g (W.ops.T.reveal σ (a, b) δ c) = if (opened c).length ≤ 106 then some ((opened c).map ν) else none := by
  subst ha hb
  have h2 := val_reveal (hid := hides c) (p := 2) (by omega) (by omega) k2
  have h3 := val_reveal (hid := hides c) (p := 3) (by omega) (by omega) k3
  have e : (heap 2).count (hides c) + (heap 3).count (hides c) = (opened c).length := by
    rw [count_eq, count_eq, ← List.length_append]; rfl
  simp only [Whole.ops, wholeOps, Vrf.Vole.hashed, wholeTree]
  erw [e]
  by_cases h : (opened c).length ≤ 106
  · rw [if_neg (by simpa using h), if_pos h, val_bind, val_bind]
    erw [h2, h3]
    rw [← List.map_append]; rfl
  · rw [if_pos (by simpa using h), if_neg h]; rfl
theorem last_val (h i) : val T.g (W.ops.C.last h i) = if work T h i < 128 then some (drawn T h i) else none := by
  split <;> rename_i a
  · exact (congrArg (val T.g) (if_pos a)).trans rfl
  · exact (congrArg (val T.g) (if_neg a)).trans rfl

theorem chal_row (n : ℕ) (p : G.Pos) : chal n 0 ⟨p, trivial⟩ = bit n (row p) := by rw [chal, zero_add]; rfl
theorem mask_inl (k : Fin 8) : mask (.inl (.inl k)) = k.val := rfl
/-- The verifier's rows, from the tapes τ of its tree. -/
def seen (τ : W.S.Tapes) (f : W.S.Fix) (c : G.Chal) : W.S.Rows := fun p =>
  (∑ j with j p.2 = 1, strAt τ p.1 j + c ⟨p, trivial⟩ • (∑ j, strAt τ p.1 j + bare (f.1 ⟨p.1, trivial⟩)) : Str)
theorem corrected_eq (s) (τ τ' : W.S.Tapes) (f c) (h : ∀ i j, j ≠ Gadget.part c i → τ' i j = τ i j) :
    Shape.corrected (S := W.S) (Shape.rows s τ' c) f c = seen τ f c := funext fun p => by
  have r : Shape.rows (S := W.S) s τ' c p = (∑ j : Idx 10 with j p.2 ≠ c ⟨p, trivial⟩, strAt τ p.1 j : Str) := by
    rw [Shape.rows, spot_eq]
    refine sum_congr rfl fun j hj => ?_
    rw [share_eq, strAt, strAt, h _ _ fun e => (mem_filter.1 hj).2 (by rw [e]; exact spot_eq c p)]
  rw [Shape.corrected, dif_pos trivial, spot_eq, r, seen]
  have two : ∀ x : ZMod 2, x = 0 ∧ (∀ y : ZMod 2, y ≠ x ↔ y = 1) ∨ x = 1 := by decide
  rcases two (c ⟨p, trivial⟩) with ⟨e, n⟩ | e
  · simp only [n]; rw [e, zero_smul, zero_smul, add_zero, add_zero]
  · have dbl : ∀ x : Str, x + x = 0 := fun x => by ext <;> exact CharTwo.add_self_eq_zero _
    rw [e, one_smul, one_smul, ← sum_filter_add_sum_filter_not univ (fun j : Idx 10 => j p.2 = 1) (strAt τ p.1), ← add_assoc, ← add_assoc, dbl, zero_add]
    exact Prod.ext rfl (add_zero _).symm
/-- The verifier's tags. -/
abbrev tagsOf (T : Tables) (σ : BitVec 256) (r : W.S.Rows) (γ : G.E → Vrf.Vole.Bits W.S.Mask) (c : G.Chal) : W.S.Tags :=
  Shape.tags (S := W.S) r fun e => hashes T σ (Shape.label (S := W.S) r) e + Gadget.form e c • γ e
theorem recover_val (π : Proof W.ops) (τ : W.S.Tapes) (hτ : ∀ i j, τ i j = T.g (.leaf σ i j (ν (spotOf ⟨i, j⟩))))
    (ho : π.opening = (opened π.later.c).map ν) (ha : (opened π.later.c).length ≤ 106)
    (k : ∀ q ∈ opened π.later.c, Kids T.g (expandAt σ) ν q) : val T.g (W.ops.recover σ π) =
    some ((fun i j => if j = Gadget.part π.later.c i then π.hidden i else (τ i j).1, π.fix, π.garbled),
      tagsOf T σ (seen τ π.fix π.later.c) π.garbled π.later.c) := by
  obtain ⟨s, h1, h2⟩ := regrow_val ha k
  rw [← ho] at h1
  unfold Ops.recover
  simp only [h1, val_bind, val_allD, val_all, val_pure]
  have e : ∀ i j, j ≠ Gadget.part π.later.c i → val T.g (if j = Gadget.part π.later.c i then pure (π.hidden i, 0, 0)
      else W.ops.leaf σ i j (s i j)) = τ i j := fun i j h => by rw [if_neg h, h2 i j h, hτ]; rfl
  rw [corrected_eq s τ _ _ _ e]
  refine congrArg some (Prod.ext (Prod.ext (funext₂ fun i j => ?_) rfl) rfl)
  by_cases h : j = Gadget.part π.later.c i
  · dsimp only; rw [if_pos h, if_pos h]; rfl
  · exact (congrArg Prod.fst (e i j h)).trans (if_neg h).symm
/-- The sum of the constraints with the weights that h gives. -/
abbrev weighed (T : Tables) (s : W.R.St) (h : BitVec 256) (x : W.S.Wit ⊕ W.S.Pad → Gf 128) : Gf 128 :=
  ∑ k, T.g (.chi h) k * constraint setup.β (setup.data s) k fun w => x (.inl (.inr w))
theorem replay_val (s σ f q) (π : W.ops.C.Later) : val T.g (W.ops.C.replay s σ f q π) =
    let h1 := T.g (.first none σ f ()); let Δ := G.lift π.c
    let h2 := T.g (.second h1 π.α (Rel.beta (S := W.S) W.R s () (T.g (.one h1)).1 π.α q Δ) ())
    T.g (.third h2 π.a (Rel.const (S := W.S) (weighed T s h2) π.a q Δ)) := by
  simp only [Chain.replay, val_bind]; rfl
theorem ground_val {s π f q h} (e1 : val T.g (W.ops.salt s π.sent) = σ) (e2 : val T.g (W.ops.recover σ π) = some (f, q))
    (e3 : val T.g (W.ops.C.replay s σ f q π.later) = h) : val T.g (ground s π) = work T h π.later.ctr := by
  subst e3
  simp only [ground, val_bind, e1, e2, val_map]; rfl
end VrfRefine.AsconRing
