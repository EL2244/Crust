import ThresholdCircuits.Tower.SpectralGap
import ThresholdCircuits.Tower.Vertices
import Shared.Algebra.Fields.Defs

/-!
# There are towers with arbitrarily many colours

The graph `V n` consists of the vertices with `(r + 1) n` coordinates over the field with 64 elements, and it covers the
graph below by forgetting `r + 1` of them. Without one colour the shears act freely, so all clusters are copies of one
orbit. That orbit inherits the Heisenberg relations, and with them the Poincaré inequality. The translates of the origin
form the cube.
-/

noncomputable section

namespace ThresholdCircuits.Tower

open Finset

section Relations

variable {F K Γ Γ' : Type} {X : K × F → Γ → Γ} {X' : K × F → Γ' → Γ'} {k l : K}
  (rel : ∀ w w', (∀ v, walk X w v = walk X w' v) → ∀ v, walk X' w v = walk X' w' v)
include rel

/-! An action that satisfies all the relations of another one inherits its properties. -/

theorem Commutes.of_relations (h : Commutes (fun c => X (k, c)) fun c => X (l, c)) :
    Commutes (fun c => X' (k, c)) fun c => X' (l, c) := fun a b => rel [(l, b), (k, a)] [(k, a), (l, b)] (h a b)

variable [Field F]

theorem IsAction.of_relations (h : IsAction fun c => X (k, c)) : IsAction fun c => X' (k, c) :=
  ⟨rel [(k, 0)] [] h.zero, fun a b => rel [(k, b), (k, a)] [(k, a + b)] (h.add a b)⟩

theorem Heisenberg.of_relations (hX : ∀ k, IsAction fun c => X (k, c))
    (h : Heisenberg (fun c => X (k, c)) fun c => X (l, c)) : Heisenberg (fun c => X' (k, c)) fun c => X' (l, c) := by
  obtain ⟨Z, hZ, hk, hl, relation⟩ := h
  have add (k a b v) : X (k, a) (X (k, b) v) = X (k, a + b) v := (hX k).add a b v
  have zero (k v) : X (k, 0) v = v := (hX k).zero v
  obtain ⟨z, hz⟩ : ∃ z : F → List (K × F), ∀ c v, walk X (z c) v = Z c v :=
    ⟨fun c => [(l, -1), (k, c), (l, 1), (k, -c)], fun c v => by
      have := relation c 1 (X (l, -1) v)
      simp only at this
      simp [this, add, zero]⟩
  refine ⟨fun c => walk X' (z c), ⟨rel (z 0) [] (by simpa [hz] using hZ.zero), fun a b => ?_⟩, fun a b v => ?_,
    fun a b v => ?_, fun a b => ?_⟩
  · simpa using rel (z b ++ z a) (z (a + b)) (by simpa [hz] using hZ.add a b)
  · simpa using rel ((k, b) :: z a) (z a ++ [(k, b)]) (by simpa [hz] using (hk a b).eq) v
  · simpa using rel ((l, b) :: z a) (z a ++ [(l, b)]) (by simpa [hz] using (hl a b).eq) v
  · simpa using rel [(k, a), (l, b)] ((l, b) :: z (a * b) ++ [(k, a)]) (by simpa [hz] using relation a b)

end Relations

variable {F : Type} [Field F] [Fintype F] {h : ℕ} [NeZero h]

/-- The clusters satisfy a Poincaré inequality. -/
theorem poincare_orbit (hF : Fintype.card F = 64) (two : (2 : ZMod h) ≠ 0) (i : ZMod h) (v₀ : Vertex F h 0)
    [Fintype (Orbit (shearVertex ∘ without i) v₀)] :
    Poincare (Orbit.step (act := shearVertex ∘ without i) (v₀ := v₀)) 1 := by
  have rel (w w' : List _) (e : ∀ u : ℕ → F, walk (shear ∘ without i) w u = walk (shear ∘ without i) w' u)
      (v : Orbit (shearVertex ∘ without i) v₀) : walk Orbit.step w v = walk Orbit.step w' v :=
    Subtype.ext (by rw [Orbit.coe_walk, Orbit.coe_walk]; exact (walk_eq_iff i w w' _).2 e)
  have action (k : Option (ZMod h)) : IsAction fun c : F => (shear ∘ without i) (k, c) := by
    by_cases hk : k = some i
    · constructor <;> simp [without, hk]
    · simpa [without, hk] using isAction_shear (F := F) two k
  have near (k : Option (ZMod h)) : k ∈ ({next (next k), none, (next k).map (· - 1)} : Finset _) := by
    cases k <;> simp [next]
  refine poincare_of_heisenberg hF (fun k c => Orbit.step (k, c)) (fun k => (action k).of_relations rel)
    (fun k => {next k, none, k.map (· - 1)}) (fun _ => card_le_three) (fun k l => ?_)
    fun f hf => Orbit.connected f fun g => hf g.1 g.2
  by_cases hk : k = some i
  · exact .inl (Commutes.of_relations rel fun _ _ _ => by simp [without, hk])
  by_cases hl : l = some i
  · exact .inl (Commutes.of_relations rel fun _ _ _ => by simp [without, hl])
  by_cases e : l = next k
  · subst e
    exact .inr ⟨by simp, near k, .inl (Heisenberg.of_relations rel action
      (by simpa [without, hk, hl] using heisenberg_shear (F := F) two k))⟩
  by_cases e' : k = next l
  · subst e'
    exact .inr ⟨near l, by simp, .inr (Heisenberg.of_relations rel action
      (by simpa [without, hk, hl] using heisenberg_shear (F := F) two l))⟩
  exact .inl (Commutes.of_relations rel (by simpa [without, hk, hl] using commutes_shear (F := F) e' e))

/-- The binary digits of a number, six at a time, as a sequence over the field with 64 elements. -/
structure IsDigits (digits : ℕ → ℕ → F) : Prop where
  xor : ∀ x y, digits (x ^^^ y) = digits x + digits y
  injective : ∀ N, ∀ x < 2 ^ (6 * N), ∀ y < 2 ^ (6 * N), trunc N (digits x) = trunc N (digits y) → x = y

theorem exists_digits : ∃ digits : ℕ → ℕ → GaloisField 2 6, IsDigits digits := by
  let e := (Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 6) (GaloisField.finrank 2 (by norm_num))).equivFun.symm
  refine ⟨fun x m => e fun j => if x.testBit (6 * m + j) then 1 else 0, fun x y => funext fun m => ?_,
    fun N x hx y hy same => ?_⟩
  · refine Eq.trans (congrArg e (funext fun j => ?_)) (map_add e _ _)
    simp only [Nat.testBit_xor, Pi.add_apply]
    cases x.testBit (6 * m + j) <;> cases y.testBit (6 * m + j) <;> rfl
  · rw [← Nat.mod_eq_of_lt hx, ← Nat.mod_eq_of_lt hy, ← Nat.ofBits_testBit, ← Nat.ofBits_testBit]
    refine congrArg Nat.ofBits (funext fun j => ?_)
    have := congrFun (e.injective (congrFun same ⟨j / 6, by omega⟩)) ⟨j % 6, by omega⟩
    simp only [Nat.div_add_mod] at this
    revert this
    cases x.testBit j <;> cases y.testBit j <;> decide

/-- A vertex is a vertex of the graph below, together with its last `k` coordinates. -/
def forget (N k : ℕ) : Vertex F h (N + k) ≃ Vertex F h N × (Fin k → F) :=
  ((Fin.appendEquiv N k).symm.prodCongr (.refl _)).trans
    ⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩

omit [Fintype F] [NeZero h] in
theorem forget_shearVertex (N k : ℕ) (g : Option (ZMod h) × F) (v : Vertex F h (N + k)) :
    (forget N k (shearVertex g v)).1 = shearVertex g (forget N k v).1 :=
  Prod.ext ((trunc_shear (N := N) g (pad v.1)).trans
    (congrArg (shearFin g) (funext fun m => pad_val v.1 (Fin.castAdd _ m)))) rfl

variable (F) in
/-- The shape of the clusters that are left without the colour `i`. -/
abbrev ShearCluster (i : ZMod h) : Type := Orbit (shearVertex ∘ without i) (translate 0 : Vertex F h 0)

variable [CharP F 2] (two : (2 : ZMod h) ≠ 0)
include two

/-- Without the colour `i`, a graph and its cover fall apart into clusters in the same way. -/
theorem exists_clusters (N k : ℕ) (i : ZMod h) :
    ∃ (O : Type) (_ : Fintype O) (down : ShearCluster F i × O ≃ Vertex F h N)
      (up : ShearCluster F i × O × (Fin k → F) ≃ Vertex F h (N + k)),
      (∀ a o f, (forget N k (up (a, o, f))).1 = down (a, o)) ∧
      ∀ g, g.1 ≠ some i → ∀ a o, shearVertex g (down (a, o)) = down (Orbit.step g a, o) ∧
        ∀ f, shearVertex g (up (a, o, f)) = up (Orbit.step g a, o, f) := by
  obtain ⟨O, hO, down, up, lies_above, equivariant⟩ :=
    exists_split (act := shearVertex ∘ without i) (act' := shearVertex ∘ without i) (shearVertex ∘ without i)
      (translate 0 : Vertex F h 0) (fun _ => shearVertex_shearVertex two _) (fun _ => shearVertex_shearVertex two _)
      (fun w w' v => by rw [walk_eq_iff, walk_eq_iff]) (fun w w' v => by rw [walk_eq_iff, walk_eq_iff]; exact id)
      (forget N k) fun g => forget_shearVertex N k _
  refine ⟨O, hO, down, up, lies_above, fun g hg a o => ?_⟩
  have same : without i g = g := by simp [without, hg]
  simpa only [Function.comp_apply, same] using equivariant g a o

/-- The lowest graph consists of the labels alone, so the size of a cluster divides their number. -/
theorem card_shearCluster_dvd (i : ZMod h) : Nat.card (ShearCluster F i) ∣ Nat.card (labels F (2 * h)) := by
  obtain ⟨O, _, down, -⟩ := exists_clusters (F := F) two 0 0 i
  refine ⟨Nat.card O, ?_⟩
  rw [← Nat.card_prod, Nat.card_congr down, Nat.card_prod]
  simp

omit [Fintype F] in
/-- The translates of the origin form a Boolean cube whose translations are short walks. -/
theorem IsDigits.exists_cube {digits : ℕ → ℕ → F} (hd : IsDigits digits) (k n : ℕ) :
    ∃ cube : ℕ → Vertex F h (k * n), Set.InjOn cube {x | x < 2 ^ (6 * k * n)} ∧
      ∀ mask, ∃ word : List (Option (ZMod h) × F), word.length ≤ (2 * h + 1) * (k + 2 * h) * (n + 1) ∧
        ∀ x, walk shearVertex word (cube x) = cube (x ^^^ mask) := by
  refine ⟨fun x => translate (digits x), fun x hx y hy same => ?_, fun mask => ?_⟩
  · exact hd.injective (k * n) x (by rwa [← mul_assoc]) y (by rwa [← mul_assoc]) (congrArg Prod.fst same)
  obtain ⟨w, short, hw⟩ := exists_walk_translate two (k * n) (digits mask)
  refine ⟨w, short.trans ?_, fun x => by simp only [hd.xor, hw]⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith only [])

/-- The tower with `h` colours over `F`. -/
theorem IsDigits.exists_tower {digits : ℕ → ℕ → F} (hd : IsDigits digits) (hF : Fintype.card F = 64) :
    ∃ 𝒯 : Tower, Fintype.card 𝒯.Colour = h := by
  have := Classical.decEq F
  have := Fintype.ofFinite (labels F (2 * h))
  have finite (i : ZMod h) := Fintype.ofFinite (ShearCluster F i)
  obtain ⟨r, hr⟩ : ∃ r, Nat.card (labels F (2 * h)) = 64 ^ r := ⟨Module.finrank F (labels F (2 * h)), by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := labels F (2 * h)), hF]⟩
  exact ⟨{
    Colour := ZMod h, Gen := Option (ZMod h) × F, Fiber := Fin (r + 1) → F
    V n := Vertex F h ((r + 1) * n)
    Cluster := ShearCluster F
    vertexDecidableEq _ := Classical.decEq _, clusterFintype := finite, clusterDecidableEq _ := Classical.decEq _
    colour := Prod.fst
    card_colour i := (card_le_card_of_injOn (t := univ) Prod.snd (fun _ _ => by simp) fun g hg g' hg' e =>
      Prod.ext (by simp at hg hg'; rw [hg, hg']) e).trans hF.le
    act := shearVertex
    act_act := shearVertex_shearVertex two
    cover {n} v := (forget ((r + 1) * n) (r + 1) v).1
    cover_act {n} := forget_shearVertex ((r + 1) * n) (r + 1)
    growth := 6 * (r + 1)
    growth_pos := by omega
    card_fiber := by simp [hF, pow_mul]
    card_vertex n := by simp [hF, pow_mul, mul_comm (Fintype.card _)]
    step _ := Orbit.step
    step_step i g a := Subtype.ext (shearVertex_shearVertex two _ _)
    step_removed i g a hg := Subtype.ext ((walk_eq_iff i [g] [] a.1).2 (by simp [without, hg]))
    poincare i := @poincare_orbit _ _ _ _ _ hF two i _ (finite i)
    card_cluster_dvd i := by
      rw [← Nat.card_eq_fintype_card]
      exact (card_shearCluster_dvd two i).trans ⟨64, by rw [hr]; simp [hF, pow_succ]⟩
    split n := exists_clusters two ((r + 1) * n) (r + 1)
    cube := ⟨_, hd.exists_cube two (r + 1)⟩ }, by simp⟩

omit [NeZero h] two in
/-- **There are towers with arbitrarily many colours.** -/
theorem exists_tower (h₀ : ℕ) : ∃ 𝒯 : Tower, h₀ ≤ Fintype.card 𝒯.Colour := by
  have two : (2 : ZMod (h₀ + 3)) ≠ 0 := fun e => by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 (h₀ + 3)).1 (by exact_mod_cast e))
    omega
  obtain ⟨digits, hd⟩ := exists_digits
  obtain ⟨𝒯, colours⟩ := hd.exists_tower two (GaloisField.fintype_card 2 6 (by norm_num))
  exact ⟨𝒯, by omega⟩

end ThresholdCircuits.Tower
