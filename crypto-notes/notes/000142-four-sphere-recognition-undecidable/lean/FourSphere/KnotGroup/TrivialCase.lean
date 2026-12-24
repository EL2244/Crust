import FourSphere.KnotGroup.Relations

/-!
# The case `w = 1`: the long relation comes apart (Section 5)

We work in any group in which the relations of `Π` hold, and turn one dial at a time. The element `λ` of the paper is
`r ^ k`.
-/
namespace FourSphere

variable {G : Type} [Group G] {m : ℕ} {p : Parameters m} {c : Blocks m G} {J J' : Block m} {ρ : G}

/-! ## The periods -/

/-- The number of clicks by which `σ` turns a dial. -/
def Block.clicks : Block m → ℤ
  | .B | .E => 1
  | _ => 2

theorem Parameters.coprime (p : Parameters m) (h : J ≠ .V) (h' : J' ≠ .V) (ne : J ≠ J') :
    IsCoprime (p.period J : ℤ) (p.period J') :=
  Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (p.prime J) (p.prime J')).2 (mt (p.distinct J J' h h') ne))

theorem Parameters.coprime_clicks (p : Parameters m) (J : Block m) : IsCoprime J.clicks (p.period J) := by
  have ne : 2 ≠ p.period J := by have := p.large J; cases J <;> simp [p.period_V, p.period_Z] at this ⊢ <;> omega
  have := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Nat.prime_two (p.prime J)).2 ne)
  cases J <;> first | exact this | exact isCoprime_one_left

theorem Parameters.coprime_k (p : Parameters m) (h : J ∈ [Block.Z, .A, .B]) : IsCoprime p.k (p.period J) :=
  let ⟨t, eq⟩ := p.k_ZAB J h
  ⟨1, -t, by linear_combination eq⟩

namespace Blocks

/-! ## Turning one dial -/

/-- The element `ρ`, called `σ_J` in the paper, is a power of `σ` that turns the dial `J` by one click and leaves the
other coupled dials alone. -/
structure Turns (c : Blocks m G) (p : Parameters m) (J : Block m) (ρ : G) : Prop where
  power : ∃ t : ℤ, c.σ ^ t = ρ
  block : IsBlock (p.period J) (c.dial J) ρ
  y : ∀ J', J' ≠ .V → J' ≠ J → Commute ρ (c.y J')

theorem Turns.commute (turns : c.Turns p J ρ) {g : G} (h : Commute c.σ g) : Commute ρ g :=
  let ⟨t, eq⟩ := turns.power
  eq ▸ h.zpow_left t

theorem σ_r : Commute c.σ c.r := (Commute.refl _).mul_left (.refl _)

theorem σ_zpow (t : ℤ) : c.σ ^ t = (c.r ^ t) ^ (2 : ℤ) := by rw [σ, ← zpow_two, ← zpow_mul, ← zpow_mul, mul_comm]

namespace Relations

variable (R : c.Relations p)
include R

theorem v_sq : c.x .V * c.x .V = 1 := (p.period_V ▸ R.block .V).letter_sq

theorem z_sq : c.x .Z * c.x .Z = 1 := (p.period_Z ▸ R.block .Z).letter_sq

theorem r_z : Commute c.r (c.x .Z) := (R.block .Z).commute_letter

theorem s_sq : c.s * c.s = c.σ := by rw [s, R.r_z.symm.mul_mul_mul_comm, R.z_sq, mul_one, σ]

theorem r_eq : c.r = c.value (.of .s * .of .z) := by simp [value, s, mul_assoc, R.z_sq]

theorem σ_eq (h : J ≠ .V) : c.σ = c.meridian J ^ J.clicks := by
  cases J <;> simp [meridian, Block.clicks, pow_two, R.s_sq, σ] at h ⊢

theorem σ_shifts (h : J ≠ .V) : Shifts c.σ (c.dial J) J.clicks := R.σ_eq h ▸ (R.block J).zpow_shifts _

theorem σ_centralizes (J : Block m) (h : J ≠ .V) {t : ℤ} (dvd : (p.period J : ℤ) ∣ t) :
    Centralizes (c.σ ^ t) (c.dial J) :=
  (R.block J).centralizes ((R.σ_shifts h).zpow t) (dvd.mul_right _)

theorem σ_x (h : J ≠ .V) : Commute c.σ (c.x J) := R.σ_eq h ▸ (R.block J).commute_letter.zpow_left _

theorem σ_value (w : FreeGroup Letter) : Commute c.σ (c.value w) := by
  induction w using FreeGroup.induction_on with
  | of l => cases l <;> simp [value, s, σ_r, R.σ_x]
  | _ => simp [*]

theorem σ_e (i : Fin (m + 1)) : Commute c.σ (c.e i) := by
  induction i using Fin.induction with
  | zero => exact R.σ_x nofun
  | succ i ih => exact ih.bracket_right (R.σ_x nofun)

/-- Each coupled dial can be turned by itself. -/
theorem exists_turns (h : J ≠ .V) : ∃ ρ, c.Turns p J ρ := by
  obtain ⟨l, mem⟩ : ∃ l : List (Block m), ∀ J, J ∈ l ↔ J ≠ .V := ⟨(Finset.univ.erase .V).toList, by simp⟩
  obtain ⟨t, block, others⟩ := exists_turn l (fun J => (R.block J).toIsDial) (fun J h => R.σ_shifts ((mem J).1 h))
    ((mem J).2 h) (p.coprime_clicks J) fun J' h' => p.coprime ((mem J').1 h') h
  exact ⟨_, ⟨t, rfl⟩, block, fun J' h' ne => others J' ((mem J').2 h') ne 0⟩

/-- Lemma 3.3, for the centralizer of an element `f` and a power of `σ`. -/
theorem centralizes_dials {f : G} {t : ℤ} (l : List (Block m)) (nodup : l.Nodup) (coupled : ∀ J ∈ l, J ≠ .V)
    (coprime : ∀ J ∈ l, IsCoprime t (p.period J)) (h : Commute f (c.σ ^ t))
    (h' : Commute f ((c.σ ^ t) ^ᶜ (l.map c.y).prod)) : ∀ J ∈ l, Centralizes f (c.dial J) := fun J hJ i =>
  dials_mem (.centralizer {f}) l nodup (fun J => (R.block J).toIsDial)
    (fun J h => ⟨(R.σ_shifts (coupled J h)).zpow t, (coprime J h).mul_left (p.coprime_clicks J)⟩)
    (fun J h J' h' => p.coprime (coupled J' h') (coupled J h)) (by rintro _ rfl; exact h) (by rintro _ rfl; exact h')
    J hJ i f rfl

/-- A turn of `C` or of some `Dⱼ` does not change the words `qᵢ`. -/
theorem commute_q (turns : c.Turns p J ρ) (hJ : ∀ J' ∈ [Block.Z, .A, .B], J' ≠ J) (i : Fin m) :
    Commute ρ (c.q p i) := by
  have y (J') (h : J' ∈ [Block.Z, .A, .B] := by simp) := turns.y J' (by grind) (hJ J' h)
  exact (turns.commute ((R.σ_value _).mul_right (R.σ_e _).inv_right)).mul_right
    (((y .Z).mul_right (y .A)).mul_right (y .B))

/-- Nor does it change a part of the long product in which its dial does not occur. -/
theorem commute_tail (turns : c.Turns p J ρ) (hJ : ∀ J' ∈ [Block.Z, .A, .B], J' ≠ J) (l : List (Fin m))
    (hl : ∀ i ∈ l, .D i ≠ J) : Commute ρ ((l.map (c.T p)).prod * c.U) := by
  refine .mul_right (.list_prod_right _ _ (List.forall_mem_map.2 fun i hi => ?_)) ?_
  · have q := R.commute_q turns hJ i
    exact (q.mul_right (turns.y (.D i) nofun (hl i hi))).mul_right q.inv_right
  · have y (J') (h : J' ∈ [Block.Z, .A, .B] := by simp) := turns.y J' (by grind) (hJ J' h)
    have b := (y .Z).mul_right (y .A)
    exact (((y .B).inv_right.mul_right b).mul_right (y .B)).mul_right b.inv_right

/-! ## The five lemmas -/

/-- The long relation writes `r` as a product of two involutions, so `v` inverts `r`. -/
theorem v_inverts (t : ℤ) : (c.r ^ t) ^ᶜ c.x .V = (c.r ^ t)⁻¹ := by
  rw [zpow_conjBy, ← inv_zpow]
  congr 1
  rw [R.long]
  generalize c.g p = g
  simp [conjBy, inv_eq_of_mul_eq_one_right R.v_sq, ← mul_assoc, R.v_sq]

/-- **Lemma 5.1.** Turning the dial `C` eliminates `v`, and shows that `λ ^ᶜ P = x_C`. -/
theorem step_C : (c.r ^ p.k) ^ᶜ c.P p = c.x .C := by
  obtain ⟨ρ, turns⟩ := R.exists_turns (J := .C) nofun
  have hP : Commute ρ (c.P p) := R.commute_tail turns (by simp) _ (by simp)
  have long : c.x .V ^ᶜ (c.P p * c.y .C * (c.P p)⁻¹) = c.x .V * c.r ^ p.k := by
    obtain ⟨j, hj, hk⟩ : ∃ j, (1 - p.k) / 2 = j ∧ p.k = -j + 1 + -j := ⟨_, rfl, by have := p.k_odd; omega⟩
    have : c.x .V ^ᶜ c.g p = c.x .V * c.r := by rw [R.long, ← mul_assoc, R.v_sq, one_mul]
    rw [← conjBy_conjBy_inv (c.x .V ^ᶜ _) (c.r ^ j), ← conjBy_mul (c.x .V), ← hj, ← g, hj, this, hk, zpow_add,
      zpow_add_one, zpow_neg]
    conv_rhs => rhs; lhs; lhs; rw [← R.v_inverts]
    simp [conjBy, mul_assoc]
  set ξ := (c.r ^ p.k) ^ᶜ c.P p
  set ι := c.x .V ^ᶜ c.P p with hι
  have start : c.dial .C 0 ^ᶜ ι = c.dial .C 0 * ξ⁻¹ := by
    simp only [ξ, hι, ← inv_mul_eq_iff_eq_mul.2 long]
    simp [y, conjBy, mul_assoc]
  have inverts : ρ ^ᶜ ι = ρ⁻¹ := by
    have : ρ ^ᶜ c.x .V = ρ⁻¹ := by
      obtain ⟨t, rfl⟩ := turns.power
      rw [σ_zpow, ← zpow_mul, R.v_inverts]
    rw [show ι = (c.P p)⁻¹ * c.x .V * c.P p from rfl, conjBy_mul, conjBy_mul, hP.symm.inv_left.conjBy_eq, this,
      hP.symm.inv_right.conjBy_eq]
  have all (i : ℤ) : c.dial .C i ^ᶜ ι = c.dial .C (-i) * ξ⁻¹ := by
    have fixed : Commute ρ ξ := ((turns.commute σ_r).zpow_right _).conjBy_right hP
    have distrib (x y : G) : x ^ᶜ y ^ᶜ ι = x ^ᶜ ι ^ᶜ (y ^ᶜ ι) := by clear_value ι; simp [conjBy, mul_assoc]
    rw [turns.block.eq_conjBy i, distrib, start, zpow_conjBy, inverts, inv_zpow', mul_conjBy, ← turns.block.eq_conjBy,
      (fixed.zpow_left _).inv_right.conjBy_eq]
  have rel := congrArg (· ^ᶜ ι) (turns.block.rel 0)
  simp only [mul_conjBy, inv_conjBy, all] at rel
  clear_value ξ
  have rel : c.dial .C 0 * ξ⁻¹ = c.dial .C (-1) * (c.dial .C (-2))⁻¹ := by simpa [mul_assoc] using rel
  rw [x, ← turns.block.mul_eq_letter (-3) 0, turns.block.rel (-3), mul_inv_eq_iff_eq_mul.1 rel]
  simp [mul_assoc]

/-- **Lemma 5.2.** From left to right, a turn of each dial `Dᵢ` takes the factor `Tᵢ` off the long product. -/
theorem step_D : (∀ i, Centralizes ((c.r ^ p.k) ^ᶜ c.q p i) (c.dial (.D i))) ∧ (c.r ^ p.k) ^ᶜ c.U = c.x .C := by
  suffices ∀ l : List (Fin m), l.Nodup → (c.r ^ p.k) ^ᶜ ((l.map (c.T p)).prod * c.U) = c.x .C →
      (∀ i ∈ l, Centralizes ((c.r ^ p.k) ^ᶜ c.q p i) (c.dial (.D i))) ∧ (c.r ^ p.k) ^ᶜ c.U = c.x .C by
    simpa using this _ (List.nodup_finRange m) R.step_C
  intro l nodup eq
  induction l with
  | nil => simpa using eq
  | cons i l ih =>
    obtain ⟨ρ, turns⟩ := R.exists_turns (J := .D i) nofun
    have hq := R.commute_q turns (by simp) i
    have tail := R.commute_tail turns (by simp) l (by grind)
    rw [List.map_cons, List.prod_cons, mul_assoc, conjBy_mul, T, conjBy_mul _ _ (c.q p i)⁻¹,
      conjBy_mul _ (c.q p i)] at eq
    have centralizes : Centralizes ((c.r ^ p.k) ^ᶜ c.q p i) (c.dial (.D i)) := by
      refine turns.block.centralizes_of_commute (((turns.commute σ_r).zpow_right _).conjBy_right hq) ?_
      have := ((turns.commute (R.σ_x (J := .C) nofun)).conjBy_right tail.inv_right).conjBy_right hq
      rwa [← eq, conjBy_conjBy_inv, conjBy_inv_conjBy] at this
    rw [y, (centralizes 0).symm.conjBy_eq, conjBy_conjBy_inv] at eq
    simpa [centralizes] using ih (List.nodup_cons.1 nodup).2 eq

/-- **Lemma 5.3.** The letter `dᵢ` commutes with every word in `z`, `α`, `s`, `β`, and with `eᵢ hᵢ eᵢ⁻¹`. -/
theorem d_commutes (i : Fin m) :
    (∀ w, Commute (c.x (.D i)) (c.value w)) ∧ Commute (c.x (.D i)) (c.h p i ^ᶜ (c.e i.castSucc)⁻¹) := by
  have conj : Commute (c.x (.D i)) ((c.r ^ p.k) ^ᶜ c.q p i) := (R.step_D.1 i).letter.symm
  have fixed : Commute c.σ (c.value (p.κ i) * (c.e i.castSucc)⁻¹) := (R.σ_value _).mul_right (R.σ_e _).inv_right
  rw [h, ← conjBy_mul]
  rw [q, conjBy_mul] at conj
  generalize c.value (p.κ i) * (c.e i.castSucc)⁻¹ = f at conj fixed
  have dials := R.centralizes_dials (f := c.x (.D i)) [.Z, .A, .B] (by simp) (by simp) (fun _ => p.coprime_k)
    (R.σ_centralizes (.D i) nofun (p.k_D i)).letter.symm <| by
      have := conj.zpow_right 2
      rw [← zpow_conjBy, ← zpow_conjBy, ← σ_zpow, (fixed.zpow_left _).symm.conjBy_eq] at this
      simpa [mul_assoc] using this
  have s : Commute (c.x (.D i)) c.s := (R.block (.D i)).commute_letter.symm
  constructor
  · intro w
    induction w using FreeGroup.induction_on with
    | of l => cases l <;> rw [value, FreeGroup.lift_apply_of] <;> first | exact s | exact (dials _ (by simp)).letter
    | _ => simp [*]
  · have y (J) (h : J ∈ [Block.Z, .A, .B] := by simp) : Commute (c.x (.D i)) (c.y J) := dials J h 0
    have odd := conj.conjBy_right (((y .Z).mul_right (y .A)).mul_right (y .B)).inv_right
    have even := (s.mul_right s).zpow_right ((1 - p.k) / 2)
    rw [R.s_sq, ← (fixed.zpow_left _).symm.conjBy_eq, σ_zpow, ← zpow_mul] at even
    have := odd.mul_right even
    rwa [conjBy_conjBy_inv, ← mul_conjBy, ← zpow_add, show p.k + (1 - p.k) / 2 * 2 = 1 by have := p.k_odd; omega,
      zpow_one] at this

/-- **Lemma 5.4.** The last factor makes `β` commute with `z` and `α`. -/
theorem step_B : ∀ J ∈ [Block.Z, .A], Commute (c.x .B) (c.x J) := by
  obtain ⟨ρ, turns⟩ := R.exists_turns (J := .B) nofun
  have still := R.σ_centralizes .B nofun (dvd_mul_left _ p.k)
  have b : Commute ρ (c.y .Z * c.y .A) := by simp [turns.y]
  have centralizes : Centralizes ((c.σ ^ (p.k * p.period .B)) ^ᶜ (c.y .Z * c.y .A)) (c.dial .B) := by
    refine turns.block.centralizes_of_commute (((turns.commute (.refl _)).zpow_right _).conjBy_right b) ?_
    have := (((turns.commute (R.σ_x (J := .C) nofun)).zpow_right (p.period .B)).zpow_right 2).conjBy_right b
    rwa [← R.step_D.2, ← zpow_conjBy, ← zpow_conjBy, ← zpow_mul c.r, ← σ_zpow, U, conjBy_mul _ _ (c.y .Z * c.y .A)⁻¹,
      conjBy_inv_conjBy, conjBy_mul, conjBy_mul _ (c.y .B)⁻¹,
      (show Commute (c.y .B) _ from (still 0).symm).inv_left.conjBy_eq] at this
  refine fun J hJ => (R.centralizes_dials [.Z, .A] (by simp) (by simp) (fun J hJ => ?_) still.letter.symm
    (by simpa using centralizes.letter.symm) J hJ).letter
  exact (p.coprime_k (by grind)).mul_left (p.coprime nofun (by grind) (by grind))

/-- So the four letters commute as they do in `Δ`. -/
theorem letters_commute :
    ∀ l ∈ [Letter.z, .α], ∀ l' ∈ [Letter.s, .β], Commute (c.value (.of l)) (c.value (.of l')) := by
  simp only [List.forall_mem_cons, value, FreeGroup.lift_apply_of]
  exact ⟨⟨R.r_z.symm.mul_right (.refl _), (R.step_B .Z (by simp)).symm, nofun⟩,
    ⟨(R.block .A).commute_letter.symm, (R.step_B .A (by simp)).symm, nofun⟩, nofun⟩

/-- **Lemma 5.5.** The iterated commutator `eⱼ` commutes with the first `j` of the `hᵢ`. -/
theorem step_E (j : Fin (m + 1)) (i : Fin m) (lt : i.val < j) : Commute (c.h p i) (c.e j) := by
  induction j using Fin.induction with
  | zero => cases lt
  | succ j ih =>
    obtain ⟨words, conj⟩ := R.d_commutes j
    have d : Commute (c.h p i) (c.x (.D j)) := by rw [h, R.r_eq]; exact ((words _).conjBy_right (words _)).symm
    obtain rfl | ne := eq_or_ne i j
    · have := (conj.conjBy_both (c.e i.castSucc)).symm
      rw [conjBy_inv_conjBy] at this
      simpa [bracket, conjBy, mul_assoc] using this.inv_right.mul_right d
    · exact (ih (by grind)).bracket_right d

/-- **The test element of a word in `H` is trivial.** Conjugation gives an action of `Δ` on the centralizer of `σ`, and
the generators of `H` fix `eₘ`. -/
theorem test_eq_one {w : FreeGroup Letter} (mem : Δ.value w ∈ Δ.H p.κ) : c.test w = 1 := by
  let Z := Subgroup.centralizer {c.σ}
  let value : FreeGroup Letter →* Z := c.value.codRestrict Z fun w => by rintro _ rfl; exact R.σ_value w
  let e : Z := ⟨c.e (.last m), by rintro _ rfl; exact R.σ_e _⟩
  let act : Z →* MulAut Z := MulAut.conj
  have fixes (g x : Z) : act g x = x ↔ Commute g.1 x.1 := mul_inv_eq_iff_eq_mul.trans Subtype.ext_iff
  have coe (w) : (value w).1 = c.value w := rfl
  obtain ⟨φ, eq⟩ := Δ.exists_hom (act.comp value)
    (by rw [← map_mul]; exact MulEquiv.ext fun x => (fixes _ x).2 (by simp [coe, Blocks.value, R.z_sq]))
    (by rw [← map_mul]; exact MulEquiv.ext fun x => (fixes _ x).2 (by
      simpa [coe, Blocks.value, R.s_sq] using show Commute c.σ x.1 from x.2 _ rfl))
    fun l hl l' hl' => (show Commute (value _) (value _) from Subtype.ext (R.letters_commute l hl l' hl')).map act
  have : Δ.H p.κ ≤ (MulAction.stabilizer (MulAut Z) e).comap φ := (Subgroup.closure_le _).2 <| by
    rintro _ ⟨i, rfl⟩
    show φ (_ ^ᶜ _) e = e
    rw [show (.z, .z) ^ᶜ Δ.value (p.κ i) = Δ.value ((.of .s * .of .z) ^ᶜ p.κ i) by simp [Δ.value], eq]
    exact (fixes _ e).2 (by rw [coe, map_conjBy, ← R.r_eq]; exact R.step_E (.last m) i i.2)
  have : φ _ e = e := this mem
  rw [eq] at this
  exact bracket_eq_one.2 ((fixes _ e).1 this)

end Relations

end Blocks

end FourSphere
