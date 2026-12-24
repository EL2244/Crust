import Vrf.Vole.AesHide.Proof.Quantum.Narrow
import Vrf.Vole.AesHide.Proof.Quantum.Plan
/-! # The changes of tables in the games are local moves, and laws of patch -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Finset Function Moves
open scoped ENNReal
variable {P : Params} {α A : Type} {r : ℕ}

theorem one_def : (1 : Ω P) = (fun _ => 0, fun _ => 1, fun _ => 1) := rfl
theorem local_tab : Local (tab (P := P)) := by
  rintro ρ (z | ⟨k, _ | _, x⟩ | ⟨k, _ | _, x⟩)
  · exact ⟨.ask (.inl z) fun v => .ret (ρ.1 z + v), ⟨rfl, le_rfl, fun _ => trivial⟩, fun _ => rfl⟩
  · exact ⟨.ask (.inr (.inl (k, false, (ρ.2.1 k).symm x))) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, fun _ => rfl⟩
  · exact ⟨.ask (.inr (.inl (k, true, x))) fun v => .ret (ρ.2.1 k v), ⟨rfl, le_rfl, fun _ => trivial⟩, fun _ => rfl⟩
  · exact ⟨.ask (.inr (.inr (k, false, (ρ.2.2 k).symm x))) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, fun _ => rfl⟩
  · exact ⟨.ask (.inr (.inr (k, true, x))) fun v => .ret (ρ.2.2 k v), ⟨rfl, le_rfl, fun _ => trivial⟩, fun _ => rfl⟩
theorem det_of {ρ t : Ω P → Ω P} (h : Narrow tab r ρ) (e : ∀ u, ρ u * u = t u) : Det tab r t :=
  h.congr fun u => by rw [← e, mul_inv_cancel_right]
theorem narrow_hash (z : Pt P) : Narrow tab 1 fun u : Ω P => u.1 z := Narrow.read (tab := tab) (.inl z)
theorem narrow_lo (k x : Blk) : Narrow tab 1 fun u : Ω P => u.2.1 k x := Narrow.read (tab := tab) (.inr (.inl (k, true, x)))
theorem narrow_hi (k : Dg) (x : Blk) : Narrow tab 1 fun u : Ω P => u.2.2 k x := Narrow.read (tab := tab) (.inr (.inr (k, true, x)))

theorem mean_invol {β γ : Type} [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (s : β × γ → β × γ) (h : Involutive s)
    (g : β × γ → ℝ≥0∞) : (mean (unif β) fun a => mean (unif γ) fun b => g (s (a, b))) = mean (unif β) fun a => mean (unif γ) fun b => g (a, b) :=
  (mean_unif_prod fun x => g (s x)).symm.trans ((mean_unif_equiv h.toPerm g).trans (mean_unif_prod g))
/-! ## Patches -/
section Patch
variable (S S' : Place P → Prop) (B B' u : Ω P)
theorem Ω.ext' {u u' : Ω P} (h1 : ∀ z, u.1 z = u'.1 z) (h2 : ∀ k, u.2.1 k = u'.2.1 k) (h3 : ∀ k, u.2.2 k = u'.2.2 k) : u = u' :=
  Prod.ext (funext h1) (Prod.ext (funext h2) (funext h3))
theorem patch_left : patch S B 1 * u = patch S (B * u) u := by
  refine Ω.ext' (fun _ => ?_) (fun _ => ?_) fun _ => ?_ <;> simp only [patch, mul_def, one_def] <;> split <;> simp
theorem patch_right : u * patch S B 1 = patch S (u * B) u := by
  refine Ω.ext' (fun _ => ?_) (fun _ => ?_) fun _ => ?_ <;> simp only [patch, mul_def, one_def] <;> split <;> simp
theorem patch_patch : patch S B (patch S' B' u) = patch (fun c => S c ∨ S' c) (patch S B B') u := by
  refine Ω.ext' (fun _ => ?_) (fun _ => ?_) fun _ => ?_ <;> simp only [patch] <;> split_ifs <;> simp_all
theorem patch_back : patch S (patch S B B') (patch S B' B) = B := by
  refine Ω.ext' (fun _ => ?_) (fun _ => ?_) fun _ => ?_ <;> simp only [patch] <;> split_ifs <;> rfl
theorem patch_congr {S S' : Place P → Prop} (h : ∀ c, S c ↔ S' c) : patch S B u = patch S' B u := by
  rw [show S = S' from funext fun c => propext (h c)]
theorem patch_none (h : ∀ c, ¬ S c) : patch S B u = u := by simp [patch, h]
variable [Fintype (Pt P)] (f : Ω P → ℝ≥0∞)
/-- A table that is patched from another uniform table is uniform. -/
theorem mean_patch : (mean (unif (Ω P)) fun B => mean (unif (Ω P)) fun B' => f (patch S B B')) = mean (unif (Ω P)) f := by
  simpa only [mean_const] using mean_invol (fun x : Ω P × Ω P => (patch S x.1 x.2, patch S x.2 x.1))
    (fun x => Prod.ext (patch_back ..) (patch_back ..)) fun x => f x.1
/-- Two patches are one. -/
theorem mean_patch_patch : (mean (unif (Ω P)) fun B => mean (unif (Ω P)) fun B' => f (patch S B (patch S' B' u))) =
    mean (unif (Ω P)) fun B => f (patch (fun c => S c ∨ S' c) B u) := by
  simp only [patch_patch]; exact mean_patch S fun B => f (patch _ B u)
theorem mean_patch_left : (mean (unif (Ω P)) fun B => f (patch S B 1 * u)) = mean (unif (Ω P)) fun B => f (patch S B u) := by
  simp only [patch_left]; exact mean_unif_equiv (Equiv.mulRight u) fun B => f (patch S B u)
theorem mean_patch_right : (mean (unif (Ω P)) fun B => f (u * patch S B 1)) = mean (unif (Ω P)) fun B => f (patch S B u) := by
  simp only [patch_right]; exact mean_unif_equiv (Equiv.mulLeft u) fun B => f (patch S B u)
theorem moves_patch {F : Ω P → PMF (A × Ω P)} (h : Moves tab r F) :
    Moves tab r fun u => (unif (Ω P)).bind fun B => F (patch S B u) :=
  (Moves.draw (unif (Ω P)) fun B => h.shift local_tab (patch S B 1)).congr fun u => ext_mean fun g => by
    simp only [mean_bind]; exact mean_patch_left S u fun v => mean (F v) g
end Patch

/-! ## Writes -/
theorem det_hash (z : Pt P) (v : z.Ans) : Det tab 1 fun u : Ω P => (update u.1 z v, u.2) :=
  det_of ((narrow_hash z).map fun x => ((update (fun _ => 0) z (v - x), fun _ => 1, fun _ => 1) : Ω P)) fun u => by
    refine Ω.ext' (fun z' => ?_) (fun _ => one_mul _) fun _ => one_mul _
    by_cases e : z' = z
    · subst e; simp [mul_def]
    · simp [mul_def, update_of_ne e]
theorem det_setSalt (s : P.St) (σ : Dg) : Det tab 1 (setSalt s σ) := det_hash (.salt s) σ
/-- One entry of AES-128, and one of AES-256. -/
theorem det_lo (k x y : Blk) : Det tab 1 fun u : Ω P => (u.1, update u.2.1 k (Equiv.swap (u.2.1 k x) y * u.2.1 k), u.2.2) :=
  det_of ((narrow_lo k x).map fun v => ((fun _ => 0, update (fun _ => 1) k (Equiv.swap v y), fun _ => 1) : Ω P)) fun u => by
    refine Ω.ext' (fun z' => zero_add _) (fun k' => ?_) fun _ => one_mul _
    by_cases e : k' = k
    · subst e; simp [mul_def]
    · simp [mul_def, update_of_ne e]
theorem det_hi (k : Dg) (x y : Blk) : Det tab 1 fun u : Ω P => (u.1, u.2.1, update u.2.2 k (Equiv.swap (u.2.2 k x) y * u.2.2 k)) :=
  det_of ((narrow_hi k x).map fun v => ((fun _ => 0, fun _ => 1, update (fun _ => 1) k (Equiv.swap v y)) : Ω P)) fun u => by
    refine Ω.ext' (fun z' => zero_add _) (fun _ => one_mul _) fun k' => ?_
    by_cases e : k' = k
    · subst e; simp [mul_def]
    · simp [mul_def, update_of_ne e]
theorem det_spend (K : Dg) (f : Coin P → Blk) : Det tab (Fintype.card (Coin P)) (spend K f) := by
  have (l : List (Coin P)) : Det tab l.length fun u : Ω P => (u.1, u.2.1, update u.2.2 K
      (l.foldr (init := u.2.2 K) fun j π => Equiv.swap (π (num (caddr P j))) (f j) * π)) := by
    induction l with
    | nil => exact Narrow.congr Det.id fun u => by simp
    | cons j l ih => exact Narrow.congr (Det.comp local_tab ih (det_hi K (num (caddr P j)) (f j))) fun u => by simp
  exact (this univ.toList).mono (by simp)
theorem card_Coin (ok : P.Ok) : Fintype.card (Coin P) ≤ 148 := by
  have := ok.trees; have := ok.masks; simp; omega
theorem det_lay (J : Finset (Slot P)) (key arg ans : Slot P → Blk) : Det tab (Fintype.card (Slot P)) (lay J key arg ans) :=
  det_of (((Narrow.pi fun j => narrow_lo (key j) (arg j)).map fun v => ((fun _ => 0, fun k =>
      if h : ∃ j ∈ J, key j = k then Equiv.swap (v h.choose) (ans h.choose) else 1, fun _ => 1) : Ω P)).mono (by simp)) fun u => by
    refine Ω.ext' (fun z' => zero_add _) (fun k => ?_) fun _ => one_mul _
    simp only [mul_def, lay]
    split
    · next h => rw [h.choose_spec.2]
    · exact one_mul _

/-! ## Runs with written digests -/
variable (y : Fin 5 → Option Dg)
theorem narrow_cover (z : Z P) : Narrow tab 1 fun u => tab (cover y u) z := by
  rcases z with z | z | z
  · cases z
    exacts [(narrow_hash (.salt _)).map (y 0).getD, (narrow_hash (.coins ..)).map (y 1).getD, narrow_hash (.lane _),
      (narrow_hash (.first ..)).map (y 2).getD, (narrow_hash (.second ..)).map (y 3).getD, (narrow_hash (.third ..)).map (y 4).getD,
      narrow_hash (.delta ..)]
  · exact Narrow.read (tab := tab) (.inr (.inl z))
  · exact Narrow.read (tab := tab) (.inr (.inr z))
theorem det_stamp : ∀ D : Log (V P), Det tab (2 * D.length) (stamp y D)
  | [] => Narrow.congr Det.id fun u => by simp [stamp]
  | ⟨.inr x, v⟩ :: D => Narrow.congr ((det_stamp D).mono (by simp)) fun u => by simp [stamp]
  | ⟨.inl z, v⟩ :: D => by
    refine Narrow.congr (Narrow.mono (Det.look (narrow_cover y (.inl z)) fun v =>
      Det.comp local_tab (det_stamp D) (det_hash z v)) (by simp; omega)) fun u => congrArg (· * u⁻¹) ?_
    refine Prod.ext (funext fun z' => ?_) rfl
    by_cases e : z' = z
    · subst e; simp [stamp, tab]
    · simp [stamp, update_of_ne e, Ne.symm e]
variable {p : Prog (Z P) (V P) α}
theorem narrow_runW (h : Cost Qrom.all p r) : Narrow tab (3 * r) fun u => ((runW y p u).1, (runW y p u).2 * u⁻¹) :=
  ((Narrow.bind (r' := 2 * r) (g := fun b u => (b.1, (if b.2.length ≤ r then stamp y b.2 u else u) * u⁻¹))
    ((Narrow.traced h).through (narrow_cover y)) fun b => Narrow.map (b.1, ·) (by
      split
      · exact (det_stamp y b.2).mono (by omega)
      · exact Det.id)).mono (by omega)).congr fun u => by simp [runW, length_trace _ h.2.law]
theorem moves_runW {p : Prog (Z P) (V P) A} (h : Cost Qrom.all p r) : Moves tab (3 * r) fun u => .pure (runW y p u) :=
  Moves.det (narrow_runW y h)
variable [Fintype (Pt P)]
theorem moves_bare (s : P.St) : Moves tab 1 (bare s) := Moves.drawMap _ fun σ => Moves.pure none (det_setSalt s σ)
theorem serving_eq (wit : P.St → Option (Bits P.S.Wit)) (K) : serving wit K =
    fun s u => if (wit s).isSome then K s ((wit s).getD 0) u else bare s u := by
  funext s u; unfold serving; cases wit s <;> rfl
end Vrf.Vole.Cipher
