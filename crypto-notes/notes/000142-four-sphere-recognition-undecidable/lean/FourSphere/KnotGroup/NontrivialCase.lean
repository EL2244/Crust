import FourSphere.KnotGroup.NontrivialCase.Encoding

/-!
# The case `w ≠ 1`: the test element survives (Section 6)

Steps 1 and 2 gave a group in which the encoding works. Here we adjoin the block `C`, the involution `v` and the rest of
the switch, so that the long relation holds and nothing collapses.
-/
namespace FourSphere

open Function Multiplicative
open BlockGroup (dial μ)

variable {G : Type} [Group G] {m n : ℕ} {k : ℤ}

/-! ## Step 3: the block `C` -/

/-- The element `x⁻¹ μᵏ` of `Π(n)`, which the relation `x_C = λ` kills. -/
def BlockGroup.defect (n : ℕ) (k : ℤ) : BlockGroup n := (letter (dial n))⁻¹ * μ n ^ k

open BlockGroup (defect)

/-- It is central, because `x` and `μᵏ` both turn the dial by six clicks. -/
theorem BlockGroup.defect_central (six : (n : ℤ) ∣ k - 6) (g) : Commute (defect n k) g := by
  have b := isBlock n
  refine generated (.centralizer {defect n k}) ?_ ?_ g _ rfl <;> rintro _ rfl
  · exact (b.commute_letter.inv_right.mul_right ((Commute.refl _).zpow_right k)).symm
  · exact b.centralizes (b.letter_shifts.inv.mul (b.zpow_shifts k)) (by rwa [neg_add_eq_sub]) 0

/-- A block with the meridian `r` is attached to a group `Λ` in which `rᵏ` is central. It commutes with the kernel of
`ε`, and the only relation that it acquires is `x = rᵏ`. -/
theorem exists_central_product {Λ : Type} [Group Λ] (large : 7 ≤ n) (six : (n : ℤ) ∣ k - 6)
    (ε : Λ →* Multiplicative ℤ) {r : Λ} (hr : ε r = ofAdd 1) (central : ∀ g, Commute (r ^ k) g) :
    ∃ (E : Type) (_ : Group E) (i : Λ →* E) (f : BlockGroup n →* E), Injective i ∧ f (μ n) = i r ∧
      (∀ P, ε P = 1 → Commute (i P) (f (dial n 0))) ∧ ∀ g, f g = 1 ↔ ∃ j : ℤ, defect n k ^ j = g := by
  have b := BlockGroup.isBlock n
  obtain ⟨η, ημ, ηa⟩ := IsBlock.exists_hom (n := n) (a := fun _ => 1) (μ := r) ⟨⟨by simp, by simp⟩, by simp [Shifts]⟩
  let N := Subgroup.zpowers (defect n k, r ^ k)
  have : N.Normal := ⟨by
    rintro _ ⟨j, rfl⟩ g
    have : Commute (defect n k, r ^ k) g := Prod.ext (BlockGroup.defect_central six g.1) (central g.2)
    exact ⟨j, eq_mul_inv_of_mul_eq (this.zpow_left j)⟩⟩
  obtain ⟨E, _, π, ker⟩ : ∃ (E : Type) (_ : Group E) (π : BlockGroup n × Λ →* E),
      ∀ g h, π (g, h) = 1 ↔ ∃ j : ℤ, defect n k ^ j = g ∧ (r ^ k) ^ j = h :=
    ⟨_, _, QuotientGroup.mk' N, fun _ _ => (QuotientGroup.eq_one_iff _).trans (exists_congr fun _ => Prod.ext_iff)⟩
  refine ⟨E, inferInstance, π.comp (((zpowersHom _ (μ n)).comp ε).prod (.id Λ)), π.comp ((MonoidHom.id _).prod η),
    (injective_iff_map_eq_one _).2 fun g e => ?_, by simp [hr, ημ],
    fun P hP => Commute.map (f := π) (Prod.ext (by simp [hP]) (by simp [ηa])), fun g => (ker _ _).trans ?_⟩
  · -- The group `Λ` embeds because the letter has infinite order.
    obtain ⟨j, eq, rfl : _ = g⟩ := (ker _ _).1 e
    rw [defect, (b.commute_letter.zpow_left k).symm.inv_left.mul_zpow] at eq
    have : (zpowersHom _ (μ n)).comp ε r = μ n := by simp [hr]
    rw [map_zpow, map_zpow, this] at eq
    obtain rfl : j = 0 := injective_zpow_iff_not_isOfFinOrder.2 (infiniteOrder_letter large) (by simpa using eq)
    exact zpow_zero _
  · refine exists_congr fun j => and_iff_left_of_imp ?_
    rintro (rfl : _ = g)
    simp [defect, letter, ημ, ηa]

/-- The block `C` is attached along the centralizer of `λ = rᵏ`, so that `x_C = λ` and `P` commutes with `y_C`. -/
theorem exists_block_C (large : 7 ≤ n) (six : (n : ℤ) ∣ k - 6) (ε : G →* Multiplicative ℤ) {r P : G}
    (hr : ε r = ofAdd 1) (hP : ε P = 1) (commutes : Commute (r ^ k) P) :
    ∃ (E : Type) (_ : Group E) (i : G →* E) (f : BlockGroup n →* E), Injective i ∧ f (μ n) = i r ∧
      Commute (i P) (f (dial n 0)) ∧ ∀ g, f g = 1 ↔ ∃ j : ℤ, defect n k ^ j = g := by
  let Λ := Subgroup.centralizer {r ^ k}
  let r' : Λ := ⟨r, by rintro _ rfl; exact (Commute.refl r).zpow_left k⟩
  let P' : Λ := ⟨P, by rintro _ rfl; exact commutes⟩
  obtain ⟨Λ', _, i, f, inj, hμ, hy, ker⟩ := exists_central_product large six (ε.comp Λ.subtype) (r := r') hr
    fun g => Subtype.ext (by simpa using g.2 _ rfl)
  obtain ⟨E, _, old, new, old_inj, new_inj, glue⟩ := exists_amalgam Λ.subtype i fun _ =>
    (map_eq_one_iff _ Λ.subtype_injective).trans (map_eq_one_iff _ inj).symm
  exact ⟨E, inferInstance, old, new.comp f, old_inj, (congrArg new hμ).trans (glue r').symm,
    (show old P = _ from glue P') ▸ (hy P' hP).map new, fun g => (map_eq_one_iff _ new_inj).trans (ker g)⟩

/-! ## Step 4: the involution -/

/-- The reflection `θ` inverts `x⁻¹ μᵏ`, so it acts on the image of the block `C`. An involution that acts as `θ`
satisfies the long relation. -/
theorem exists_long_relation (odd : k % 2 = 1) (f : BlockGroup n →* G)
    (ker : ∀ g, f g = 1 ↔ ∃ j : ℤ, defect n k ^ j = g) :
    ∃ (E : Type) (_ : Group E) (i : G →* E) (v : E), Injective i ∧ v * v = 1 ∧
      i (f (μ n)) = v * v ^ᶜ (i (f (dial n 0)) * i (f (μ n)) ^ ((1 - k) / 2)) := by
  obtain ⟨θ, twice, θμ, θx, θy⟩ := exists_reflection n
  have x : f (letter (dial n)) = f (μ n) ^ k := by simpa [defect, inv_mul_eq_one] using (ker _).2 ⟨1, rfl⟩
  obtain ⟨E, _, i, v, inj, sq, acts⟩ := exists_involution f θ twice fun g e => by
    obtain ⟨j, rfl⟩ := (ker g).1 e
    simp [defect, θμ, θx, x]
  refine ⟨E, inferInstance, i, v, inj, sq, ?_⟩
  have inverts := acts (μ n ^ ((1 - k) / 2))
  have turn := congrArg (fun g => i (f g)) θy
  simp only [map_mul, map_inv, ← acts, x, map_zpow] at turn
  simp only [map_zpow, θμ, map_inv, inv_zpow] at inverts
  generalize i (f (μ n)) = r at *
  generalize i (f (dial n 0)) = y at *
  -- So `v` inverts `r`, and `v ^ᶜ y = v rᵏ`.
  obtain ⟨j, hj, one⟩ : ∃ j, (1 - k) / 2 = j ∧ 1 = j + k + j := ⟨_, rfl, by omega⟩
  rw [hj] at inverts ⊢
  calc r = ((r ^ j) ^ᶜ v)⁻¹ * r ^ k * r ^ j := by rw [inverts, inv_inv, ← zpow_add, ← zpow_add, ← one, zpow_one]
    _ = v * v ^ᶜ (y * r ^ j) := by
      rw [← turn]
      simp only [conjBy, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
      rw [inv_eq_of_mul_eq_one_right sq]

/-! ## Step 5: the block `V` -/

/-- The switch is attached along its letter, so that its meridian is free from every element of infinite order. -/
theorem exists_block_V {v : G} (sq : v * v = 1) (ne : v ≠ 1) :
    ∃ (E : Type) (_ : Group E) (i : G →* E) (a : ℤ → E) (μ : E), IsBlock 3 a μ ∧ letter a = i v ∧
      ∀ u, ¬IsOfFinOrder u → FreePair (i u) μ := by
  obtain ⟨K, _, _, a, μ, b, two⟩ := exists_finite_block
  obtain ⟨X, _, old, new, inj, -, glue⟩ := exists_amalgam (zpowersHom G v) (zpowersHom K (letter a)) fun _ => by
    simp only [zpowersHom_apply, ← orderOf_dvd_iff_zpow_eq_one, two, orderOf_eq_prime ((pow_two v).trans sq) ne]
  obtain ⟨E, _, i, t, commutes, free⟩ := exists_free_centralizer new.range (μ := new μ) ⟨μ, rfl⟩
  refine ⟨E, inferInstance, i.comp old, _, _, ((b.map new).map i).mul fun j => commutes _ ⟨a j, rfl⟩, ?_,
    fun u infinite => free _ fun j ⟨g, eq⟩ => ?_⟩
  · rw [← map_letter, ← map_letter]
    exact congrArg i (by simpa using (glue (ofAdd 1)).symm)
  · refine by_contra fun nonzero => infinite (inj.isOfFinOrder_iff.1 (isOfFinOrder_iff_zpow_eq_one.2 ?_))
    refine ⟨j * orderOf g, mul_ne_zero nonzero (mod_cast (orderOf_pos g).ne'), ?_⟩
    rw [zpow_mul, ← eq, zpow_natCast, ← map_pow, pow_orderOf_eq_one, map_one]

/-! ## The chain of groups -/

/-- **The long relation does not imply too much.** In some group in which all the relations of `Π` hold, the test
element of every word outside `H` is free from the meridian of the switch. -/
theorem exists_free_model (p : Parameters m) : ∃ (G : Type) (_ : Group G) (c : Blocks m G),
    c.Relations p ∧ ∀ w, Δ.value w ∉ Δ.H p.κ → FreePair (c.test w) c.μV := by
  obtain ⟨G₁, _, c₁, ε, encodes, hr, hP, commutes⟩ := exists_encodes p
  obtain ⟨G₂, _, i₂, f, inj₂, hμ, hy, ker⟩ := exists_block_C (p.large .C nofun nofun) p.k_C ε hr hP commutes
  obtain ⟨G₃, _, i₃, v, inj₃, sq, long⟩ := exists_long_relation p.k_odd f ker
  have ne : v ≠ 1 := by
    rintro rfl
    have : c₁.r = 1 := inj₂ (inj₃ (by simpa [hμ] using long))
    simpa [this] using hr.symm
  obtain ⟨G₄, _, i₄, aV, μV, blockV, letterV, free⟩ := exists_block_V sq ne
  let φ := i₄.comp (i₃.comp i₂)
  let c : Blocks m G₄ :=
    ⟨fun | .V => aV | .C => fun i => i₄ (i₃ (f (dial _ i))) | J => fun i => φ (c₁.dial J i), φ c₁.r, μV⟩
  have maps : Blocks.MapsEncoding φ c₁ c := ⟨rfl, fun J => by cases J <;> simp [c]⟩
  refine ⟨G₄, inferInstance, c, ⟨fun J => ?_, ?_⟩, fun w out => ?_⟩
  · obtain rfl | hV := eq_or_ne J .V
    · exact p.period_V ▸ blockV
    obtain rfl | hC := eq_or_ne J .C
    · exact ((hμ ▸ (BlockGroup.isBlock _).map f).map i₃).map i₄
    · exact funext (maps.dial J hV hC) ▸ maps.meridian hV ▸ (encodes.block J hV hC).map φ
  · have : Commute (c.P p) (c.y .C) := maps.P p ▸ (hy.map i₃).map i₄
    rw [Blocks.g, this.eq, mul_inv_cancel_right, show c.x .V = i₄ v from letterV]
    have := congrArg i₄ long
    simp only [map_mul, map_conjBy, map_zpow, hμ] at this
    exact this
  · rw [← maps.test]
    exact free _ fun h => encodes.detects w out (inj₂.isOfFinOrder_iff.1 (inj₃.isOfFinOrder_iff.1 h))

end FourSphere
