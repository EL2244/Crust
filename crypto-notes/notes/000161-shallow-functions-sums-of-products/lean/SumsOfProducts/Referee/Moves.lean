import SumsOfProducts.Referee.Exposing

/-!
# The two moves in Lemma 7.7

Write a function as a polynomial in the referee's string `y` and the team's string `v = (x, w)`, and deal out its terms.
The referee takes over a term that is heavy in `y`, and leaves terms of lower degree in `y`. For any other term some
member misses only a few of its bits of `y`. That member takes it over by the mirror image of the same step, leaves
terms of lower degree in `v`, and retires.
-/

noncomputable section

namespace SumsOfProducts.Referee

open Set Submodule

variable {Ω I J O O' : Type} {k : ℕ}

/-- Among the members `F`, one misses at most the fraction `1 / |F|` of a monomial. -/
theorem polys_le_iSup_light (y : Fin k → J → Ω → 𝔽₂) {F : Finset (Fin k)} (hF : F.Nonempty) (d : ℕ) :
    polys d (range (Function.uncurry y)) ≤
      ⨆ i : F, polys d (⋃ i' ≠ i.1, range (y i')) * polys (d / F.card) (range (y i)) := by
  refine polys_range_le fun S short => ?_
  obtain ⟨i, hi, light⟩ :=
    Finset.exists_card_fiber_lt_of_card_lt_mul (f := Prod.fst) (short.trans_lt (Nat.lt_mul_div_succ d hF.card_pos))
  rw [← S.prod_filter_mul_prod_filter_not (·.1 = i), mul_comm]
  refine mem_iSup_of_mem ⟨i, hi⟩ (mul_mem_mul ?_ ?_)
  · exact prod_mem_polys ((Finset.card_filter_le _ _).trans short) fun p hp =>
      subset_affine (mem_iUnion₂.2 ⟨p.1, (Finset.mem_filter.1 hp).2, p.2, rfl⟩)
  · exact prod_mem_polys (Nat.le_of_lt_succ light) fun p hp =>
      subset_affine ⟨p.2, congrArg (y · p.2) (Finset.mem_filter.1 hp).2.symm⟩

theorem range_uncurry (y : Fin k → J → Ω → 𝔽₂) : range (Function.uncurry y) = ⋃ i, range (y i) := by
  ext; simp

variable [Fintype I] [Fintype J]

/-- Adding the mask and removing it are the same operation. -/
theorem unmask (B : O → I → J → 𝔽₂) (x : I → Ω → 𝔽₂) (y : J → Ω → 𝔽₂) (w : O → Ω → 𝔽₂) :
    w + bilinear B x y + bilinear B x y = w := by
  rw [add_assoc, ZModModule.add_self, add_zero]

/-- Rewriting `t` masked bits costs `t` degrees in `x` and in `y`. -/
theorem polys_masked_le (B : O → I → J → 𝔽₂) (x : I → Ω → 𝔽₂) (y : J → Ω → 𝔽₂) (w : O → Ω → 𝔽₂) (t : ℕ) :
    polys t (range x ∪ range (w + bilinear B x y)) ≤ polys t (range w) * (polys t (range x) * polys t (range y)) := by
  simp only [polys, ← mul_pow]
  have mem {a b c} (ha : a ∈ affine (range w)) (hb : b ∈ affine (range x)) (hc : c ∈ affine (range y)) :=
    mul_mem_mul ha (mul_mem_mul hb hc)
  refine pow_le_pow_left' (affine_le.2 ⟨by simpa using mem one_mem_affine one_mem_affine one_mem_affine, ?_⟩) t
  rintro _ (⟨i, rfl⟩ | ⟨o, rfl⟩)
  · simpa using mem one_mem_affine (subset_affine ⟨i, rfl⟩) one_mem_affine
  · refine Submodule.add_mem _ (by simpa using mem (subset_affine ⟨o, rfl⟩) one_mem_affine one_mem_affine)
      (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => smul_mem _ _ ?_)
    simpa using mem one_mem_affine (subset_affine ⟨i, rfl⟩) (subset_affine ⟨j, rfl⟩)

/-- The two bilinear maps, the strings and the masks of Lemma 7.7. -/
structure Game (Ω I J O O' : Type) (k : ℕ) where
  B : O → I → Fin k × J → 𝔽₂
  B' : O' → J → I ⊕ O → 𝔽₂
  x : I → Ω → 𝔽₂
  y : Fin k → J → Ω → 𝔽₂
  w : O → Ω → 𝔽₂
  w' : Fin k → O' → Ω → 𝔽₂

namespace Game

variable [Fintype O] (G : Game Ω I J O O' k)

/-- The string that the whole team knows. -/
def v : I ⊕ O → Ω → 𝔽₂ := Sum.elim G.x G.w

/-- The masked string that lets the referee take over a term. -/
def ζ : O → Ω → 𝔽₂ := G.w + bilinear G.B G.x (Function.uncurry G.y)

/-- The masked string that lets the member `i` take over a term. -/
def ζ' (i : Fin k) : O' → Ω → 𝔽₂ := G.w' i + bilinear G.B' (G.y i) G.v

def referee : Space Ω := 𝒟 ((⋃ i, range (G.y i)) ∪ range G.ζ ∪ ⋃ i, range (G.ζ' i))

def member (i : Fin k) : Space Ω := 𝒟 (range G.x ∪ range G.w ∪ (⋃ i', range (G.w' i')) ∪ ⋃ i' ≠ i, range (G.y i'))

/-- The factors that the retired members `R` have left behind. Everyone else knows them, and they are not counted. -/
def leftBy (R : Finset (Fin k)) : Space Ω := 𝒟 (⋃ i ∈ R, range (G.y i) ∪ range (G.ζ' i))

/-- The terms of degree `d` in `y` and `t` in `v`. -/
def terms (R : Finset (Fin k)) (d t : ℕ) : Space Ω :=
  G.leftBy R * polys d (range (Function.uncurry G.y)) * polys t (range G.v)

variable {G} {R : Finset (Fin k)} {i : Fin k} {g d t : ℕ}

theorem visible_le_referee : (scene G.B G.x (Function.uncurry G.y) G.w).visible ≤ G.referee :=
  determined_mono (subset_union_of_subset_left (union_subset_union_left _ (range_uncurry G.y).subset) _)

theorem leftBy_le_referee : G.leftBy R ≤ G.referee :=
  determined_mono <| iUnion₂_subset fun i _ =>
    union_subset (fun _ h => .inl (.inl (mem_iUnion.2 ⟨i, h⟩))) fun _ h => .inr (mem_iUnion.2 ⟨i, h⟩)

theorem range_v_subset_member : range G.v ⊆ G.member i := fun _ h =>
  subset_determined (.inl (.inl ((Sum.elim_range G.x G.w).subset h)))

theorem range_w'_subset_member (i' : Fin k) : range (G.w' i') ⊆ G.member i := fun _ h =>
  subset_determined (.inl (.inr (mem_iUnion.2 ⟨i', h⟩)))

theorem leftBy_le_member (active : i ∉ R) : G.leftBy R ≤ G.member i := by
  refine determined_le (iUnion₂_subset fun i' retired => ?_)
  have seen : range (G.y i') ⊆ G.member i := fun _ h =>
    subset_determined (.inr (mem_iUnion₂.2 ⟨i', fun e => active (e ▸ retired), h⟩))
  refine union_subset seen (range_subset_iff.2 fun o => Submodule.add_mem _ (range_w'_subset_member i' ⟨o, rfl⟩) ?_)
  exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun p _ =>
    smul_mem _ _ (mul_mem_determined (seen ⟨j, rfl⟩) (range_v_subset_member ⟨p, rfl⟩))

/-- A term with no bit of `y` goes to any member who is not retired. -/
theorem terms_le_member (active : i ∉ R) : G.terms R 0 t ≤ G.member i := by
  rw [terms, polys, pow_zero, mul_one]
  exact mul_le_determined (leftBy_le_member active) (polys_le_determined.trans (determined_le range_v_subset_member))

/-- A term with no bit of `v` goes to the referee. -/
theorem terms_le_referee : G.terms R d 0 ≤ G.referee := by
  rw [terms, show polys 0 (range G.v) = 1 from pow_zero _, mul_one, range_uncurry]
  exact mul_le_determined leftBy_le_referee (polys_le_determined.trans (determined_mono fun _ h => .inl (.inl h)))

/-- The referee takes over a term that is heavy in `y`. Rewriting the masks, before and after, restores less of the
degree in `y` than the exposing map removes. -/
theorem referee_takes (hB : ExposingFraction g G.B) (pos : 0 < g) (heavy : 3 * g * t ≤ d) :
    G.terms R d t ≤ G.referee ⊔ G.terms R (shrink (3 * g) d) (Fintype.card (I ⊕ O)) := by
  have degree : shrink g (d + t) + t ≤ shrink (3 * g) d := by
    have : t ≤ d / (3 * g) := (Nat.le_div_iff_mul_le (by omega)).2 (by rwa [mul_comm])
    have : d / g ≤ (d + t) / g := Nat.div_le_div_right (by omega)
    have : d / (3 * g) = d / g / 3 := by rw [Nat.div_div_eq_div_mul, mul_comm]
    have := Nat.div_le_self d g
    simp only [shrink]
    omega
  let y := Function.uncurry G.y
  let Y (n) := polys n (range y)
  let known := 𝒟 (range G.x ∪ range G.w)
  have before : polys t (range G.v) ≤ polys t (range G.ζ) * (polys t (range G.x) * Y t) := by
    have := polys_masked_le G.B G.x y (G.w + bilinear G.B G.x y) t
    rwa [unmask, ← Sum.elim_range] at this
  have after : polys t (range G.ζ) * known ≤ Y t * known :=
    calc _ ≤ polys t (range G.w) * (polys t (range G.x) * Y t) * known :=
          mul_le_mul' ((polys_mono le_rfl subset_union_right).trans (polys_masked_le G.B G.x y G.w t)) le_rfl
      _ = Y t * (polys t (range G.w) * polys t (range G.x) * known) := by ring
      _ ≤ Y t * known := mul_le_mul' le_rfl <| mul_le_determined (mul_le_determined
          (polys_le_determined.trans (determined_mono subset_union_right))
          (polys_le_determined.trans (determined_mono subset_union_left))) le_rfl
  have exposed := hB Ω G.x y G.w t (d + t) (by nlinarith)
  calc G.terms R d t
      ≤ G.leftBy R * Y d * (polys t (range G.ζ) * (polys t (range G.x) * Y t)) := mul_le_mul' le_rfl before
    _ = G.leftBy R * polys t (range G.ζ) * (polys t (range G.x) * Y (d + t)) := by simp only [Y, polys_add]; ring
    _ ≤ G.leftBy R * polys t (range G.ζ) * ((scene G.B G.x y G.w).visible ⊔ known * Y (shrink g (d + t))) :=
      mul_le_mul' le_rfl exposed
    _ ≤ _ := by
      rw [Submodule.mul_sup]
      refine sup_le_sup (mul_le_determined (mul_le_determined leftBy_le_referee
        (polys_le_determined.trans (determined_mono fun _ h => .inl (.inr h)))) visible_le_referee) ?_
      calc _ = G.leftBy R * Y (shrink g (d + t)) * (polys t (range G.ζ) * known) := by ring
        _ ≤ G.leftBy R * Y (shrink g (d + t)) * (Y t * known) := mul_le_mul' le_rfl after
        _ = G.leftBy R * Y (shrink g (d + t) + t) * known := by simp only [Y, polys_add]; ring
        _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl (polys_mono degree le_rfl))
          ((determined_mono (Sum.elim_range G.x G.w).symm.subset).trans (determined_range_le_polys G.v))

/-- The mirror image: a member who misses only `e ≤ t / g` bits of a term takes it over, and retires. -/
theorem member_takes (hB' : ExposingFraction g G.B') (active : i ∉ R) {e : ℕ} (light : g * e ≤ t) :
    G.leftBy R * (polys d (⋃ i' ≠ i, range (G.y i')) * polys e (range (G.y i))) * polys t (range G.v) ≤
      G.member i ⊔ G.terms (insert i R) d (shrink g t) := by
  have exposed : polys e (range (G.y i)) * polys t (range G.v) ≤
      𝒟 (range G.v ∪ range (G.w' i)) ⊔ 𝒟 (range (G.y i) ∪ range (G.ζ' i)) * polys (shrink g t) (range G.v) := by
    simpa only [scene, Scene.visible, Scene.low, ζ', unmask] using hB' Ω (G.y i) G.v (G.ζ' i) e t light
  rw [← mul_assoc, mul_assoc _ (polys e _)]
  refine (mul_le_mul' le_rfl exposed).trans ?_
  rw [Submodule.mul_sup, mul_mul_mul_comm]
  refine sup_le_sup ?_ ?_
  · exact mul_le_determined
      (mul_le_determined (leftBy_le_member active) (polys_le_determined.trans (determined_mono subset_union_right)))
      (determined_le (union_subset range_v_subset_member (range_w'_subset_member i)))
  · rw [← mul_assoc, terms, range_uncurry]
    refine mul_le_mul' (mul_le_mul' (mul_le_determined ?_ ?_) (polys_mono le_rfl ?_)) le_rfl
    · exact determined_mono (iUnion₂_subset fun i' h _ mem => mem_iUnion₂.2 ⟨i', Finset.mem_insert_of_mem h, mem⟩)
    · exact determined_mono fun _ mem => mem_iUnion₂.2 ⟨i, Finset.mem_insert_self i R, mem⟩
    · exact iUnion₂_subset fun i' _ _ mem => mem_iUnion.2 ⟨i', mem⟩

end Game

end SumsOfProducts.Referee
