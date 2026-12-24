import PowerBound
/-! The four last levels of the recursive design as instances of `familyLast` with `familyLast_final`. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace TowerLevels
variable {K F Pos O St Wit : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K] [Fintype K]
  [Fintype F] [CharP F 2] [Fintype Pos] {Dom : Finset K} (Λ : Level K F Pos Dom)

/-- `Level.concreteLevel` with `ζ` drawn from all of `F` and refused on the plane, as the verifier does. -/
noncomputable def refusing (past : Proto St) (π : St → Proto O) (cl : St → O → Claim F Λ.w Λ.l)
    (ext : St → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit) (ε₁ εζ εq : ℝ≥0)
    (later : St → Λ.View O → Proto Prop) (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit)
    (pr : Projection K Λ.H) : Proto (Outcome St Wit) :=
  past.bind fun a =>
  .send (Fin Λ.w → Dom → K) fun U =>
  .coin ε₁ (Pos → ZMod 2) fun ans =>
  .send (degreeLT K (2 ^ Λ.l * Λ.H + Λ.r)) fun g =>
  (π a).bind fun o =>
  .send (degreeLT F Λ.H) fun h =>
  .coin εζ F fun ζ =>
  .send (degreeLT K (2 ^ Λ.l * Λ.H + (3 * 2 ^ Λ.l - 1))) fun g₂ =>
  .coin εq ((∀ q, Λ.str q) × F) fun c =>
  let p : Λ.View O := ⟨0, U, ans, g, o, h, ζ, g₂, c.1, c.2⟩
  (later a p).bind fun acc => .done ⟨a, ζ ∉ Λ.plane ∧ p.clear (cl a o) ∧ acc, ext a (p.array A pr)⟩

variable {past : Proto St} {π : St → Proto O} {Rel : St → Wit → Prop}
  {ext : St → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit}
  (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H)

theorem refusing_of {cl : St → O → Claim F Λ.w Λ.l} {ε₁ εζ εq : ℝ≥0} {later : St → Λ.View O → Proto Prop}
    (h : (Λ.concreteLevel past π cl ext {0} ε₁ εζ εq later A pr).Knowledge Rel) :
    (refusing Λ past π cl ext ε₁ εζ εq later A pr).Knowledge Rel := by
  refine (Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1 h).mono fun a ha U => ?_)
  obtain ⟨bad, b1, b2⟩ := (Proto.rbr_bind _ _).1 ha (⟨0, rfl⟩, U)
  refine ⟨bad, b1, fun ans hb g => (Proto.rbr_bind _ _).2
    (((Proto.rbr_bind _ _).1 (b2 ans hb g)).mono fun o ho h => ?_)⟩
  obtain ⟨bz, c1, c2⟩ := ho h
  refine ⟨fun ζ => ∃ h : ζ ∈ ({ζ | ζ ∉ Λ.plane} : Finset F), bz ⟨ζ, h⟩, le_trans ?_ c1, fun ζ hζ g₂ => ?_⟩
  · have e : #{c : F | ∃ h : c ∈ ({ζ | ζ ∉ Λ.plane} : Finset F), bz ⟨c, h⟩} ≤ #{c | bz c} := by
      rw [← card_map (Function.Embedding.subtype (· ∈ ({ζ | ζ ∉ Λ.plane} : Finset F)))]
      exact card_le_card fun c hc => by
        obtain ⟨h, b⟩ := (mem_filter.1 hc).2
        exact mem_map.2 ⟨⟨c, h⟩, mem_filter.2 ⟨mem_univ _, b⟩, rfl⟩
    obtain ⟨v, hv⟩ := not_forall.1 (mt Submodule.eq_top_iff'.2 Λ.proper)
    refine (Pr_le_of_card (by convert e)).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨⟨v, by simpa using hv⟩⟩)) ?_)
    exact_mod_cast Fintype.card_subtype_le _
  · by_cases hp : ζ ∈ Λ.plane
    · exact Proto.rbr_coin_of_forall fun c => (Proto.rbr_bind _ _).2
        (Proto.rbr_of_forall (fun _ q => (q.1 hp).elim) _)
    obtain ⟨bq, d1, d2⟩ := c2 ⟨ζ, by simpa using hp⟩ (fun b => hζ ⟨_, b⟩) g₂
    exact ⟨bq, d1, fun c hc => (Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1 (d2 c hc)).mono
      fun acc q e => q e.2)⟩

/-- Sum rounds as sent: two words a round, the claim fixes the third coefficient. -/
noncomputable def twoWords : (n : ℕ) → F → Proto ((Fin n → F) × F)
  | 0, c => .done (![], c)
  | n + 1, c => .send (F × F) fun m => .coin (2 / Fintype.card F) F fun y =>
      (twoWords n (m.1 + (c + m.2) * y + m.2 * y ^ 2)).bind fun o => .done (Fin.cons y o.1, o.2)

theorem twoWords_of {n : ℕ} : ∀ {P : (Fin n → F) → F} {c : F},
    ((sumcheck 2 n).RBR fun o => ¬ o.2 c (P o.1)) → (twoWords n c).RBR fun o => o.2 ≠ P o.1 := by
  induction n with
  | zero => exact id
  | succ n ih =>
    intro P c h m
    obtain ⟨bad, b1, b2⟩ := h ⟨C m.2 * X ^ 2 + C (c + m.2) * X + C m.1, mem_degreeLE.2 degree_quadratic_le⟩
    refine ⟨bad, b1, fun y hy => (Proto.rbr_bind _ _).2 ((ih (P := fun x => P (Fin.cons y x))
      (((Proto.rbr_bind _ _).1 (b2 y hy)).mono fun o ho e => ho ⟨?_, ?_⟩)).mono fun o ho => ho)⟩
    · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination (m.1 + m.2) * CharTwo.two_eq_zero (R := F)
    · convert e using 1
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      ring

omit [CharP F 2] in
theorem sumcheck_some {n : ℕ} : ∀ {Q}, (sumcheck (F := F) 2 n).Complete Q → ∃ o, Q o := by
  induction n with
  | zero => exact fun h => ⟨_, h⟩
  | succ n ih => exact fun ⟨_, h⟩ => (ih ((Proto.complete_bind _ _).1 (h 0))).elim fun _ e => ⟨_, e⟩

theorem twoWords_complete {n : ℕ} : ∀ {P : (Fin n → F) → F} {c : F},
    ((sumcheck 2 n).Complete fun o => o.2 c (P o.1)) → (twoWords n c).Complete fun o => o.2 = P o.1 := by
  induction n with
  | zero => exact id
  | succ n ih =>
    rintro P c ⟨m, h⟩
    obtain ⟨_, hc, -⟩ := sumcheck_some ((Proto.complete_bind _ _).1 (h 0))
    have ex : ∀ y, m.1.eval y = m.1.coeff 0 + m.1.coeff 1 * y + m.1.coeff 2 * y ^ 2 := fun y => by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_of_degree_le (mem_degreeLE.1 m.2)))]
      simp [sum_range_succ]
    refine ⟨(m.1.coeff 0, m.1.coeff 2), fun y => (Proto.complete_bind _ _).2 ((ih (P := fun x => P (Fin.cons y x))
      (((Proto.complete_bind _ _).1 (h y)).mono fun o ho => ?_)).mono fun o ho => ho)⟩
    convert ho.2 using 1
    rw [← hc, ex, ex, ex]
    linear_combination (m.1.coeff 0 + m.1.coeff 2) * y * CharTwo.two_eq_zero (R := F)

variable {Λ} in
/-- `View.final` with rounds of two words. -/
noncomputable def finalTwoWords (p : Λ.View O) (m : ℕ) {n : ℕ} (c : Linear F Λ.w Λ.l n) : Proto Prop :=
  (twoWords (m + n) (c.c₀ + ∑ q : Fin Λ.t, p.γ ^ ((q : ℕ) + 1) *
    (algebraMap K F (p.U₀ (p.x q)) + Λ.v * algebraMap K F (p.target c.claim (p.x q))))).bind fun o =>
    .done (o.2 = p.summand c.A (fun b => o.1 (b.castAdd n)) fun b => o.1 (b.natAdd m))

/-- A true merged claim passes these rounds; `familyLast_complete` reaches it. -/
theorem finalTwoWords_complete (p : Λ.View O) {m n : ℕ} (c : Linear F Λ.w Λ.l n) (hm : Λ.w ≤ 2 ^ m)
    (hn : 2 ^ Λ.l * Λ.H + max Λ.r (3 * 2 ^ Λ.l - 1) ≤ 2 ^ (Λ.l + n)) (hH : 0 < Λ.H) (h1 : p.Short)
    (h2 : p.merged c.claim) : (finalTwoWords p m c).Complete id :=
  (Proto.complete_bind _ _).2 (twoWords_complete (P := fun x => p.summand c.A
    (fun b => x (b.castAdd n)) fun b => x (b.natAdd m))
    ((Proto.complete_bind _ _).1 ((familyLast_final Λ p c hm hn hH h1).2 h2)))

variable (hK : Fintype.card K = 2 ^ 64) (h3 : finrank K F = 3)
include hK h3

/-- One row: `a, b, c` are the bits of seeds, `ζ` and points (merging coin included), unground. -/
theorem level_row {w l H r t d m n As a b c : ℕ}
    (e : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, w, l, H, r, t)) (hn : #Dom = t * 2 ^ d)
    (hm : ∀ q, #(Λ.str q) = 2 ^ d) {cl : St → O → Linear F Λ.w Λ.l n}
    (hc : (Λ.inClear past π (fun a o => (cl a o).claim) ext).Knowledge Rel)
    (fit : (1 ≤ w ∧ max (2 ^ l * H + 3 * r) (2 ^ l * H + 1) ≤ As) ∧
      w ≤ 2 ^ m ∧ 2 ^ l * H + max r (3 * 2 ^ l - 1) ≤ 2 ^ (l + n) ∧ 0 < H)
    (num : (w / 2 ^ 64 : ℚ) ^ (r + 1) * (ch (t * 2 ^ d) (2 ^ l * H + r + (r + 1)) /
        ch (As - (r + 1)) (2 ^ l * H + r)) ≤ 1 / 2 ^ a ∧
      (H + r - 1 : ℕ) / ((2 ^ 64) ^ 3 - (2 ^ 64) ^ 2 : ℚ) ≤ 1 / 2 ^ b ∧
      ((max As (2 ^ l * H + (3 * 2 ^ l - 1) + r) - 1 : ℕ) / t : ℚ) ^ t / (2 ^ d : ℕ) ^ t +
        t / (2 ^ 64) ^ 3 ≤ 1 / 2 ^ c) :
    (refusing Λ past π (fun a o => (cl a o).claim) ext (1 / 2 ^ a) (1 / 2 ^ b) (1 / 2 ^ c)
      (fun a p => finalTwoWords p m (cl a p.o)) A pr).Knowledge Rel := by
  obtain ⟨x, y, z⟩ := Λ.numbers hK hn hm e num
  have hl : ∀ s (p : Λ.View O), p.Short → ¬ p.merged (cl s p.o).claim → (finalTwoWords p m (cl s p.o)).RBR Not :=
    fun s p h1 h2 => (Proto.rbr_bind _ _).2 (twoWords_of (P := fun x => p.summand (cl s p.o).A
      (fun b => x (b.castAdd n)) fun b => x (b.natAdd m))
      ((Proto.rbr_bind _ _).1 (Level.final_of (m := m) p (cl s p.o) e fit.2 h1 h2)))
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact refusing_of Λ A pr (familyLast Λ h3 hc hl {0} A pr fit.1.1 fit.2.2.2 fit.1.2 x y z)

/-- Shape Z: n = 131072, k = 496, w = 96, r = 101, A = 862, 16 points, 16 ground bits. -/
theorem recursive_Z (e : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, 96, 4, 31, 101, 16)) (hn : #Dom = 16 * 2 ^ 13)
    (hm : ∀ q, #(Λ.str q) = 2 ^ 13) {cl : St → O → Linear F Λ.w Λ.l 6}
    (hc : (Λ.inClear past π (fun a o => (cl a o).claim) ext).Knowledge Rel) :
    (refusing Λ past π (fun a o => (cl a o).claim) ext (1 / 2 ^ 143) (1 / 2 ^ 184) (1 / 2 ^ (132 - 16))
      (fun a p => finalTwoWords p 7 (cl a p.o)) A pr).Knowledge Rel :=
  level_row Λ A pr hK h3 (As := 862) e hn hm hc (by decide) (by decide +kernel)

/-- Shape S: n = 229376, k = 496, w = 48, r = 112, A = 895, 14 points, 20 ground bits. -/
theorem recursive_S (e : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, 48, 4, 31, 112, 14)) (hn : #Dom = 14 * 2 ^ 14)
    (hm : ∀ q, #(Λ.str q) = 2 ^ 14) {cl : St → O → Linear F Λ.w Λ.l 6}
    (hc : (Λ.inClear past π (fun a o => (cl a o).claim) ext).Knowledge Rel) :
    (refusing Λ past π (fun a o => (cl a o).claim) ext (1 / 2 ^ 167) (1 / 2 ^ 184) (1 / 2 ^ (132 - 20))
      (fun a p => finalTwoWords p 6 (cl a p.o)) A pr).Knowledge Rel :=
  level_row Λ A pr hK h3 (As := 895) e hn hm hc (by decide) (by decide +kernel)

/-- Shape W: n = 16384, k = 960, w = 48, r = 97, A = 1252, 32 points, 14 ground bits. -/
theorem recursive_W (e : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, 48, 5, 30, 97, 32)) (hn : #Dom = 32 * 2 ^ 9)
    (hm : ∀ q, #(Λ.str q) = 2 ^ 9) {cl : St → O → Linear F Λ.w Λ.l 6}
    (hc : (Λ.inClear past π (fun a o => (cl a o).claim) ext).Knowledge Rel) :
    (refusing Λ past π (fun a o => (cl a o).claim) ext (1 / 2 ^ 181) (1 / 2 ^ 185) (1 / 2 ^ (132 - 14))
      (fun a p => finalTwoWords p 6 (cl a p.o)) A pr).Knowledge Rel :=
  level_row Λ A pr hK h3 (As := 1252) e hn hm hc (by decide) (by decide +kernel)

/-- Shape D: n = 43008, k = 640, w = 96, r = 98, A = 935, 21 points, 16 ground bits. -/
theorem recursive_D (e : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, 96, 5, 20, 98, 21)) (hn : #Dom = 21 * 2 ^ 11)
    (hm : ∀ q, #(Λ.str q) = 2 ^ 11) {cl : St → O → Linear F Λ.w Λ.l 5}
    (hc : (Λ.inClear past π (fun a o => (cl a o).claim) ext).Knowledge Rel) :
    (refusing Λ past π (fun a o => (cl a o).claim) ext (1 / 2 ^ 168) (1 / 2 ^ 185) (1 / 2 ^ (132 - 16))
      (fun a p => finalTwoWords p 7 (cl a p.o)) A pr).Knowledge Rel :=
  level_row Λ A pr hK h3 (As := 935) e hn hm hc (by decide) (by decide +kernel)
end TowerLevels
