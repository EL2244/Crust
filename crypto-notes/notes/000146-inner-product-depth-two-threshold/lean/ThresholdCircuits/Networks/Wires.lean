import ThresholdCircuits.Networks.Basic

/-!
# Cutting wires, and adding networks

A network can be laid on any wires that have room for its load. So a bundle of wires can be cut out of it, and several
networks with the same load can be added up at the price of telling all nodes which one is meant.
-/

namespace ThresholdCircuits

open Finset

variable {ι α V W W' : Type} [Fintype W] {c : Cost} {S : Finset V} {loc : ι → V} {y τ : Load V} {T : (ι → Bool) → ℤ}

/-- The tensor of the bare wires `W`, with one leg at each end of each wire. -/
def wireTensor (W : Type) [Fintype W] (x : W ⊕ W → Bool) : ℤ := if ∀ w, x (.inl w) = x (.inr w) then 1 else 0

/-- Where the legs of `wireTensor` are. -/
def endLoc (ends : W → V × V) : W ⊕ W → V := Sum.elim (fun w => (ends w).1) fun w => (ends w).2

/-- The wires `τ` connect all points of `S` to each other. -/
def Connects (τ : Load V) (S : Finset V) : Prop :=
  ∀ f : V → Bool, (∀ e ∈ τ, f e.1 = f e.2) → ∀ u ∈ S, ∀ v ∈ S, f u = f v

/-- The wires of a smaller load can be matched with wires of a larger one that have the same ends. -/
theorem exists_embedding_of_loadOf_le [Fintype W'] {ends : W → V × V} {ends' : W' → V × V}
    (h : loadOf ends ≤ loadOf ends') : ∃ j : W ↪ W', ∀ w, ends' (j w) = ends w := by
  classical
  have (e : V × V) : Nonempty ({w // ends w = e} ↪ {w // ends' w = e}) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    have := Multiset.count_le_of_le e h
    simpa only [loadOf, Multiset.count_sum', Multiset.count_singleton, Fintype.card_subtype, card_filter,
      eq_comm (a := e)] using this
  have j := fun e => (this e).some
  refine ⟨⟨fun w => j (ends w) ⟨w, rfl⟩, fun a b hab => ?_⟩, fun w => (j (ends w) ⟨w, rfl⟩).2⟩
  have key (e e' a b) (h : (j e a).1 = (j e' b).1) : a.1 = b.1 := by
    obtain rfl : e = e' := by rw [← (j e a).2, h, (j e' b).2]
    rw [(j e).injective (Subtype.ext h)]
  exact key _ _ _ _ hab

namespace Net

/-- Lay a network on given wires. Those that it does not need are set to zero. -/
theorem on_wires [DecidableEq W] (h : Net S loc y c T) {ends : W → V × V} (hy : y ≤ loadOf ends)
    (hS : Within (loadOf ends) S) :
    ∃ F, Factors S (Sees loc ends) (c + .times (Fintype.card W) ⟨0, 1, 1⟩) F ∧ ∀ x, T x = ∑ z, F (Sum.elim x z) := by
  obtain ⟨W₀, _, _, ends₀, F, hl, hF, e⟩ := h
  obtain ⟨j, hj⟩ := exists_embedding_of_loadOf_le (hl.trans hy)
  have zero (w : W) : Factors S (Sees loc ends) ⟨0, 1, 1⟩ fun x => if x (.inr w) = false then 1 else 0 :=
    .single (hS _ (mem_loadOf.2 ⟨w, rfl⟩)).1
      ⟨fun x => by split_ifs <;> simp, (Cheap.test bitCells (.inr w) 0).congr fun x => by simp [bitCells]⟩
      fun x x' h => by simp only [h (.inr w) (.inl rfl)]
  refine ⟨_, ((hF.rename (Sum.map id j) ?_).mul (.prod {w | ¬∃ a, j a = w} zero)).mono subset_rfl ?_, fun x => ?_⟩
  · rintro (i | w) v h
    exacts [h, by simpa [Sees, hj] using h]
  · have := card_le_univ {w | ¬∃ a, j a = w}
    simp only [Cost.le_def, Cost.add_height, Cost.add_size, Cost.add_degree, Cost.times]
    omega
  rw [e]
  refine Fintype.sum_of_injective (fun z => Function.extend j z fun _ => false)
    (fun z z' h => funext fun w => by simpa only [j.injective.extend_apply] using congrFun h (j w)) _ _
    (fun z hz => ?_) fun z => ?_
  · rw [prod_boole, ite_eq_right, mul_zero]
    refine fun h => hz ⟨fun w => z (j w), funext fun w => ?_⟩
    by_cases hw : ∃ a, j a = w
    · obtain ⟨a, rfl⟩ := hw
      exact j.injective.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hw).trans (h w (mem_filter.2 ⟨mem_univ _, hw⟩)).symm
  · rw [prod_eq_one fun w hw => by exact ite_eq_left (Function.extend_apply' z (fun _ => false) w (mem_filter.1 hw).2),
      mul_one]
    refine congrArg F (funext ?_)
    rintro (i | w)
    exacts [rfl, (j.injective.extend_apply z (fun _ => false) w).symm]

/-- Cut a bundle of wires out of a network. What is left is a network `F` with new legs at the loose ends. -/
theorem cut [DecidableEq W] {ends : W → V × V} (h : Net S loc (loadOf ends + τ) c T) (hS : Within (loadOf ends + τ) S) :
    ∃ F, Net S (Sum.elim loc (endLoc ends)) τ (c + .times (Fintype.card W + τ.card) ⟨0, 1, 1⟩) F ∧
      ∀ x, T x = ∑ z, F (Sum.elim x z) * wireTensor W z := by
  classical
  obtain ⟨W', _, ends', rfl⟩ := exists_loadOf τ
  rw [← loadOf_elim] at h hS
  obtain ⟨F, hF, e⟩ := h.on_wires le_rfl hS
  let ρ (v : V) : ι ⊕ W ⊕ W' → (ι ⊕ W ⊕ W) ⊕ W' :=
    Sum.elim (.inl ∘ .inl) (Sum.map (fun w => .inr (if (ends w).1 = v then .inl w else .inr w)) id)
  obtain ⟨F', hF', e'⟩ := hF.comp_each (sees' := Sees (Sum.elim loc (endLoc ends)) ends') (fun v x i => x (ρ v i))
    fun v i => .inl ⟨ρ v i, by
      rcases i with i | w | w
      · exact id
      · by_cases h : (ends w).1 = v <;> simp [ρ, Sees, endLoc, h]
      · exact id, fun _ => rfl⟩
  refine ⟨_, ⟨W', _, inferInstance, ends', F', le_rfl, by simpa using hF', fun _ => rfl⟩, fun x => ?_⟩
  rw [e, ← (Equiv.sumArrowEquivProdArrow W W' Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_of_injective (fun z => Sum.elim z z) (fun z z' h => congrArg (· ∘ Sum.inl) h) _ _
    (fun z hz => ?_) fun z => ?_
  · rw [wireTensor, ite_eq_right, mul_zero]
    exact fun h => hz ⟨fun w => z (.inl w), funext (Sum.rec (fun _ => rfl) h)⟩
  · rw [wireTensor, ite_eq_left <| by exact fun _ => rfl, mul_one]
    refine sum_congr rfl fun u _ => (e' _ _ fun v => funext ?_).symm
    rintro (i | w | w)
    · rfl
    · by_cases h : (ends w).1 = v <;> simp [ρ, h]
    · rfl

/-- **Adding networks.** A sum of `2 ^ ℓ` networks with the same load is one network, in which the index of the summand
is sent along the tree `τ`. -/
theorem sum_index [Fintype α] {T : α → (ι → Bool) → ℤ} {ℓ n : ℕ} (h : ∀ a, Net S loc y c (T a))
    (hα : Fintype.card α ≤ 2 ^ ℓ) (hy : Within y S) (hτ : Within τ S) (conn : Connects τ S) (hS : S.Nonempty)
    (hn : y.card + τ.card * ℓ + #S * ℓ + 1 ≤ n) :
    Net S loc (y + ℓ • τ) ⟨c.height + #S * ℓ, (Fintype.card α + 1) * (c.size + 12 * n), c.degree + 4 * n⟩
      fun x => ∑ a, T a x := by
  classical
  have hℓ : ℓ ≤ #S * ℓ := Nat.le_mul_of_pos_left _ hS.card_pos
  obtain ⟨p, hp⟩ := hS
  obtain ⟨W, _, ends, rfl⟩ := exists_loadOf y
  obtain ⟨E, _, tree, rfl⟩ := exists_loadOf τ
  have mem (e : E) := hτ _ (mem_loadOf.2 ⟨e, rfl⟩)
  obtain ⟨name⟩ : Nonempty (α ↪ (Fin ℓ → Bool)) := Function.Embedding.nonempty_of_card_le (by simpa using hα)
  choose F hF eF using fun a => (h a).on_wires le_rfl hy
  -- Each point gets its own copy of the index, as new legs.
  let loc' : ι ⊕ S × Fin ℓ → V := Sum.elim loc (·.1)
  obtain ⟨F', hF', hit, miss⟩ := Factors.select (fun a => (hF a).rename (sees' := Sees loc' ends) (Sum.map .inl id)
    (by rintro (i | w) v <;> exact id)) name (fun v k => .inl (.inr (v, k))) fun _ _ => rfl
  have main : Net S loc' (loadOf ends) _ _ := ⟨W, _, inferInstance, ends, F', le_rfl, hF', fun _ => rfl⟩
  have equal := Net.wires (S := S) (loc := loc') (fun q : E × Fin ℓ => .inr (⟨_, (mem q.1).1⟩, q.2))
    (fun q => .inr (⟨_, (mem q.1).2⟩, q.2)) (fun q => (mem q.1).1) fun q => (mem q.1).2
  refine (((main.mul equal).sum fun k => k.1.2).mono subset_rfl ?_ ?_).congr fun x => ?_
  · exact add_le_add le_rfl ((loadOf_fst (κ := Fin ℓ) tree).trans (by simp)).le
  · simp only [card_loadOf] at hn
    simp only [Cost.le_def, Cost.add_height, Cost.add_size, Cost.add_degree, Cost.times, Cost.bits, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_coe, add_one_mul]
    have := Nat.mul_le_mul_left (Fintype.card α)
      (show c.size + (Fintype.card W * 1 + 1) + 2 * ℓ + 1 ≤ c.size + 12 * n by omega)
    omega
  refine Fintype.sum_of_injective (fun a k => name a k.2)
    (fun a b h => name.injective (funext fun k => congrFun h (⟨p, hp⟩, k))) _ _ (fun z hz => ?_) fun a => ?_
  · split_ifs with agree
    · rw [mul_one]
      refine sum_eq_zero fun u _ => miss _ ⟨p, hp⟩ fun a ha => hz ⟨a, funext fun ⟨v, k⟩ => (ha k).symm.trans ?_⟩
      have := conn (fun v => if h : v ∈ S then z (⟨v, h⟩, k) else false) (fun e he => by
        obtain ⟨e, rfl⟩ := mem_loadOf.1 he
        simpa [(mem e).1, (mem e).2] using agree (e, k)) p hp v v.2
      simpa [hp] using this
    · exact mul_zero _
  · rw [ite_eq_left <| by exact fun _ => rfl, mul_one, eF]
    refine sum_congr rfl fun u _ => .symm ((hit a _ fun _ _ => rfl).trans (congrArg _ (funext ?_)))
    rintro (i | w) <;> rfl

end Net

end ThresholdCircuits
