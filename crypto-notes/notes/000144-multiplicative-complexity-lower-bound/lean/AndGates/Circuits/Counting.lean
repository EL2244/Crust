import AndGates.Circuits.Wires

/-!
# Rules for counting AND gates

Linear maps are free, a product of two bits costs one gate, and costs add up when circuits are put together.
-/

namespace AndGates.HasAnds

variable {X Y Z : Type} [AddCommGroup X] [Module 𝔽₂ X] [AddCommGroup Y] [Module 𝔽₂ Y] [AddCommGroup Z] [Module 𝔽₂ Z]
  {f f' : X → Y} {A B : ℕ}

theorem mono (h : HasAnds f A) (le : A ≤ B) : HasAnds f B := h.imp fun _ h => ⟨h.1.mono le, h.2⟩

theorem congr (h : HasAnds f A) (eq : ∀ x, f x = f' x) : HasAnds f' A := funext eq ▸ h

theorem linear (φ : X →ₗ[𝔽₂] Y) : HasAnds φ 0 := ⟨_, .start, fun l => linear_mem_affine (l ∘ₗ φ)⟩

theorem const (y : Y) : HasAnds (fun _ : X => y) 0 := ⟨_, .start, fun l => const_mem_affine (l y)⟩

theorem comp {g : Y → Z} (hg : HasAnds g B) (hf : HasAnds f A) : HasAnds (fun x => g (f x)) (A + B) := by
  obtain ⟨V₀, first, hf⟩ := hf
  obtain ⟨W, second, hg⟩ := hg
  obtain ⟨V, hV, mem⟩ := second.subst f (V₀ := V₀) <| by
    rintro _ ⟨l, c, rfl⟩
    exact V₀.add_mem (hf l) (first.le (const_mem_affine c))
  exact ⟨V, first.trans hV, fun l => mem _ (hg l)⟩

theorem map (h : HasAnds f A) (φ : Y →ₗ[𝔽₂] Z) : HasAnds (fun x => φ (f x)) A := (linear φ).comp h

theorem comp_linear (h : HasAnds f A) (φ : Z →ₗ[𝔽₂] X) : HasAnds (fun z => f (φ z)) A := by
  simpa using h.comp (linear φ)

theorem pair {g : X → Z} (hf : HasAnds f A) (hg : HasAnds g B) : HasAnds (fun x => (f x, g x)) (A + B) := by
  obtain ⟨V₀, first, hf⟩ := hf
  obtain ⟨W, second, hg⟩ := hg
  obtain ⟨V, hV, mem⟩ := second.subst id (V₀ := V₀) fun _ hw => first.le hw
  refine ⟨V, first.trans hV, fun l => ?_⟩
  convert V.add_mem (hV.le (hf (l ∘ₗ .inl ..))) (mem _ (hg (l ∘ₗ .inr ..))) using 1
  funext x
  simp [← map_add]

theorem add (h : HasAnds f A) (h' : HasAnds f' B) : HasAnds (fun x => f x + f' x) (A + B) :=
  (h.pair h').map (.fst .. + .snd ..)

theorem sum {ι : Type} {f : ι → X → Y} (s : Finset ι) (h : ∀ i ∈ s, HasAnds (f i) A) :
    HasAnds (fun x => ∑ i ∈ s, f i x) (s.card * A) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const (0 : Y)
  | cons i s hi ih =>
    simp only [Finset.sum_cons, Finset.card_cons]
    exact ((h i (by simp)).add (ih fun j hj => h j (by simp [hj]))).mono (by rw [Nat.succ_mul, Nat.add_comm])

theorem pi {ι : Type} [Fintype ι] {f : X → ι → Y} (h : ∀ i, HasAnds (f · i) A) : HasAnds f (Fintype.card ι * A) := by
  classical
  exact (sum Finset.univ fun i _ => (h i).map (LinearMap.single 𝔽₂ (fun _ : ι => Y) i)).congr fun x =>
    Finset.univ_sum_single (f x)

/-- The product of two bits takes one more gate. -/
theorem mul {u v : X → 𝔽₂} (hu : HasAnds u A) (hv : HasAnds v B) : HasAnds (fun x => u x * v x) (A + B + 1) :=
  comp (g := fun p : 𝔽₂ × 𝔽₂ => p.1 * p.2)
    (hasAnds_iff.2 ⟨_, .gate .start (linear_mem_affine (.fst ..)) (linear_mem_affine (.snd ..)), gate_mem _ _⟩) (hu.pair hv)

/-- The product of `k + 1` affine functions takes `k` gates. -/
theorem prod {k : ℕ} {u : Fin (k + 1) → X → 𝔽₂} (h : ∀ i, HasAnds (u i) 0) : HasAnds (fun x => ∏ i, u i x) k := by
  induction k with
  | zero => simpa using h 0
  | succ k ih => exact ((ih fun i => h i.castSucc).mul (h (.last _))).congr fun x => (Fin.prod_univ_castSucc (u · x)).symm

/-- Every map has a circuit, as it is a sum of multiples of the indicators of points. -/
theorem exists_bound {n : ℕ} (f : Vec n → Y) : ∃ A, HasAnds f A := by
  have point (a : Vec n) : HasAnds (fun x : Vec n => ∏ i, (x i + a i + 1)) (n - 1) := by
    cases n with
    | zero => simpa using const (1 : 𝔽₂)
    | succ n => exact prod fun i => ((linear (.proj i : Vec (n + 1) →ₗ[𝔽₂] 𝔽₂)).add (const _)).add (const _)
  refine ⟨_, (sum Finset.univ fun a _ => (point a).map (LinearMap.toSpanSingleton 𝔽₂ Y (f a))).congr fun x => ?_⟩
  simp [Complexity.F2.prod_add_add_one]

end AndGates.HasAnds
