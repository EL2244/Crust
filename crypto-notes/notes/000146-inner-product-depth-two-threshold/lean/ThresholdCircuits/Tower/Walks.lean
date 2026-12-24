import ThresholdCircuits.Tower.Defs

/-!
# Walks and orbits

Let involutions act freely, in the sense that whether two walks end at the same point does not depend on where they
start. Then the set is a disjoint union of copies of one orbit, and so is every set that covers it.
-/

namespace ThresholdCircuits

variable {Gen V V' Λ Fiber : Type} {act : Gen → V → V} {act' : Gen → V' → V'}

@[simp] theorem walk_nil (v : V) : walk act [] v = v := rfl

@[simp] theorem walk_cons (g : Gen) (w : List Gen) (v : V) : walk act (g :: w) v = walk act w (act g v) := rfl

@[simp] theorem walk_append (w w' : List Gen) (v : V) : walk act (w ++ w') v = walk act w' (walk act w v) :=
  List.foldl_append

theorem map_walk (φ : V → V') (h : ∀ g v, φ (act g v) = act' g (φ v)) (w : List Gen) (v : V) :
    φ (walk act w v) = walk act' w (φ v) :=
  (List.foldl_hom φ fun v g => (h g v).symm).symm

theorem walk_reverse_walk (inv : ∀ g v, act g (act g v) = v) (w : List Gen) (v : V) :
    walk act w.reverse (walk act w v) = v := by
  induction w generalizing v with
  | nil => rfl
  | cons g w ih => simp [ih, inv]

namespace Tower

/-- The points that can be reached from `v₀`. -/
abbrev Orbit (act : Gen → V → V) (v₀ : V) : Type := {v // ∃ w, walk act w v₀ = v}

/-- The action on an orbit. -/
def Orbit.step {v₀ : V} (g : Gen) (v : Orbit act v₀) : Orbit act v₀ :=
  ⟨act g v, v.2.elim fun w h => ⟨w ++ [g], by simp [h]⟩⟩

theorem Orbit.coe_walk {v₀ : V} (w : List Gen) (v : Orbit act v₀) : (walk Orbit.step w v).1 = walk act w v.1 :=
  map_walk (act := Orbit.step) Subtype.val (fun _ _ => rfl) w v

theorem Orbit.connected {v₀ : V} (f : Orbit act v₀ → ℝ) (h : ∀ g v, f (Orbit.step g v) = f v) (a b) : f a = f b := by
  have along (w : List Gen) (v) : f (walk Orbit.step w v) = f v := by
    induction w generalizing v with
    | nil => rfl
    | cons g w ih => rw [walk_cons, ih, h]
  have (a : Orbit act v₀) : f a = f ⟨v₀, [], rfl⟩ := by
    obtain ⟨w, hw⟩ := a.2
    rw [← along w ⟨v₀, [], rfl⟩]
    exact congrArg f (Subtype.ext (by rw [Orbit.coe_walk, hw]))
  rw [this a, this b]

/-- **A free action falls apart into copies of one orbit,** and so does an action that covers it. -/
theorem exists_split [Finite V] (act₀ : Gen → Λ → Λ) (ℓ : Λ) (inv : ∀ g v, act g (act g v) = v)
    (inv' : ∀ g v, act' g (act' g v) = v)
    (free : ∀ w w' v, walk act w v = walk act w' v ↔ walk act₀ w ℓ = walk act₀ w' ℓ)
    (free' : ∀ w w' v, walk act₀ w ℓ = walk act₀ w' ℓ → walk act' w v = walk act' w' v)
    (e : V' ≃ V × Fiber) (cover : ∀ g v, (e (act' g v)).1 = act g (e v).1) :
    ∃ (O : Type) (_ : Fintype O) (down : Orbit act₀ ℓ × O ≃ V) (up : Orbit act₀ ℓ × O × Fiber ≃ V'),
      (∀ a o f, (e (up (a, o, f))).1 = down (a, o)) ∧ ∀ g a o,
        act g (down (a, o)) = down (Orbit.step g a, o) ∧ ∀ f, act' g (up (a, o, f)) = up (Orbit.step g a, o, f) := by
  let reach : Setoid V := ⟨fun u v => ∃ w, walk act w u = v, fun _ => ⟨[], rfl⟩,
    fun ⟨w, h⟩ => ⟨w.reverse, by rw [← h, walk_reverse_walk inv]⟩,
    fun ⟨w, h⟩ ⟨w', h'⟩ => ⟨w ++ w', by rw [walk_append, h, h']⟩⟩
  choose word hword using fun a : Orbit act₀ ℓ => a.2
  choose base hbase using fun o : Quotient reach => o.exists_rep
  let down (p : Orbit act₀ ℓ × Quotient reach) : V := walk act (word p.1) (base p.2)
  let up (p : Orbit act₀ ℓ × Quotient reach × Fiber) : V' := walk act' (word p.1) (e.symm (base p.2.1, p.2.2))
  have cover_walk (w v) : (e (walk act' w v)).1 = walk act w (e v).1 := map_walk (fun v => (e v).1) cover w v
  have above (a o f) : (e (up (a, o, f))).1 = down (a, o) := by simp only [up, down, cover_walk, Equiv.apply_symm_apply]
  have hdown : Function.Bijective down := by
    refine ⟨fun ⟨a, o⟩ ⟨a', o'⟩ h => ?_, fun v => ?_⟩
    · have class_eq (a o) : o = Quotient.mk reach (down (a, o)) := (hbase o).symm.trans (Quotient.sound ⟨word a, rfl⟩)
      obtain rfl : o = o' := by rw [class_eq a o, h, ← class_eq]
      exact Prod.ext (Subtype.ext (by simpa only [hword] using (free _ _ _).1 h)) rfl
    · obtain ⟨w, hw⟩ := Quotient.exact (hbase (Quotient.mk reach v))
      exact ⟨(⟨_, w, rfl⟩, Quotient.mk reach v), ((free _ _ _).2 (hword _)).trans hw⟩
  have hup : Function.Bijective up := by
    refine ⟨fun ⟨a, o, f⟩ ⟨a', o', f'⟩ h => ?_, fun v => ?_⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hdown.1 (a₁ := (a, o)) (a₂ := (a', o')) (by rw [← above a o f, h, above]))
      simpa [up, walk_reverse_walk inv'] using congrArg (walk act' (word a).reverse) h
    · obtain ⟨⟨a, o⟩, h⟩ := hdown.2 (e v).1
      have back : base o = (e (walk act' (word a).reverse v)).1 := by rw [cover_walk, ← h, walk_reverse_walk inv]
      refine ⟨(a, o, (e (walk act' (word a).reverse v)).2), ?_⟩
      simpa [up, back] using walk_reverse_walk inv' (word a).reverse v
  refine ⟨_, Fintype.ofFinite _, .ofBijective down hdown, .ofBijective up hup, above, fun g a o => ?_⟩
  have same : walk act₀ (word a ++ [g]) ℓ = walk act₀ (word (Orbit.step g a)) ℓ := by
    rw [walk_append, hword, hword]; rfl
  exact ⟨(walk_append _ [g] _).symm.trans ((free _ _ _).2 same),
    fun f => (walk_append _ [g] _).symm.trans (free' _ _ _ same)⟩

end Tower

end ThresholdCircuits
