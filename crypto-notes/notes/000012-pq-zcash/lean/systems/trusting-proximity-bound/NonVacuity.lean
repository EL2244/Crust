import LeafRows
import RecursiveLevels
import SealLastLevel
/-! Tests for emptiness: premises can be met, conclusions can fail, formats that grind exist. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace TowerLevels

/-- Why the verifier theorems name their extractors (a projection, or `polys`). `compiler_rbr_knowledge` allows any
reading `Rd`, and a reading that already holds a witness for every statement meets its conclusion with no further hypothesis. -/
theorem reading_free_for_search {B K L W M Ch Q St Wit : Type} [Field B] [Field K] [Field L] [Algebra B K]
    [Algebra B L] [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q] {Dom : Finset B} {s N : ℕ}
    (Off : Set (Fin s → M → Dom → K)) (z : Ch → Fin s → W → K[X]) (pts : Q → Set Dom)
    (π : Ch → St → Proto (Final (W × M) L)) {Rel : St → Wit → Prop} {w : Wit} (h : ∀ st, Rel st w) :
    (compile Off 0 z N π 0 pts fun _ _ => some w).Knowledge Rel :=
  (Proto.rbr_bind _ _).2 (Proto.rbr_of_forall
    (fun _ => Proto.rbr_coin_of_forall fun _ _ => ⟨w, rfl, h _⟩) _)

/-- The grinding hypothesis of the test's non-interactive theorem can be met: an oracle answer can be decoded so that
each challenge has probability exactly `2^-g / |Ch|`. -/
theorem grinding_format (Ch Rest : Type) [Fintype Ch] [Fintype Rest] [Nonempty Rest] (g : ℕ) (c : Ch) :
    Pr (fun a : Rest × Ch × (Fin g → Bool) => (if a.2.2 = fun _ => false then some a.2.1 else none) = some c)
      = (1 / 2 ^ g) / Fintype.card Ch := by
  rw [Pr_congr (F := fun a => a.2 = (c, fun _ => false)) fun a => by simp [Prod.ext_iff, and_comm], Pr_prod]
  have : (0 : ℝ) < Fintype.card Rest := Nat.cast_pos.2 Fintype.card_pos
  simp only [Pr_eq_sum, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [mul_div_cancel_left₀ _ this.ne', div_div, mul_comm]
  congr 1
  rw [sum_eq_single (c, fun _ : Fin g => false)]
  · simp
  · intro b _ h; simp [h]
  · simp

/-- The accepting event is not empty: three queries give an accepted proof, for every oracle. -/
theorem accepts_happens {Lab Ext : Type} [Fintype Ext] (H : Bool ⊕ Lab × Lab → Lab × Ext) :
    let tag : Bool ⊕ Lab × Lab → Query Unit Lab Unit :=
      Sum.elim (fun b => bif b then .init else .leaf ()) fun p => .first p.1 p.2 ()
    let adv : Prog _ (Lab × Ext) := .ask (.inl false) fun a => .ask (.inl true) fun b =>
      .ask (.inr (b.1, a.1)) fun _ => .stop
    adv.Bound 3 ∧ ∃ root tr, Accepts (adv.run tag H []) ⟨.coin 0 Ext .done, fun a => some a.2, fun _ => ()⟩
      (fun _ : Unit => []) (fun _ => Set.univ) (fun _ _ => True) root tr :=
  ⟨fun _ _ _ => trivial, _, _, ⟨1, _, .first (a₀ := H (.inl true)) (s := ())
    (a := H (.inr ((H (.inl true)).1, (H (.inl false)).1))) (by simp [Prog.run]) (by simp [Prog.run]; exact rfl) rfl⟩,
    fun _ => (), fun _ _ => .leaf (by simp [Prog.run]), trivial⟩

theorem small_sumcheck {F : Type} [Field F] [Fintype F] (h : 2 < Fintype.card F) :
    ∀ n, Small (sumcheck (F := F) 2 n)
  | 0 => trivial
  | n + 1 => fun _ => ⟨(div_lt_one (by exact_mod_cast Fintype.card_pos)).2 (by exact_mod_cast h), ⟨0⟩,
      fun _ => by apply Small.bind; exacts [fun _ => trivial, small_sumcheck h n]⟩

/-- `familyLast` is not free: with errors below 1 and nonempty strata its conclusion is FALSE for the empty
relation, whatever extractor is put in. So `hc` cannot be dropped, and accepted runs off the bad sets exist. -/
theorem familyLast_not_free {K F Pos Wit : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K]
    [Fintype K] [Fintype F] [CharP F 2] [Fintype Pos] {Dom : Finset K} (Λ : Level K F Pos Dom)
    (h3 : finrank K F = 3) (hs : ∀ q, (Λ.str q).Nonempty) {m n : ℕ} (hm : Λ.w ≤ 2 ^ m)
    (hn : 2 ^ Λ.l * Λ.H + max Λ.r (3 * 2 ^ Λ.l - 1) ≤ 2 ^ (Λ.l + n)) (hH : 0 < Λ.H)
    {ε₁ εζ εq : ℝ≥0} (h : ε₁ < 1 ∧ εζ < 1 ∧ εq < 1) (y : Fin Λ.w → F) (a : (Fin n → Bool) → F)
    (ext : Unit → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit)
    (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H)
    (f : Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H) :
    ∃ c₀, let c : Linear F Λ.w Λ.l n := ⟨y, 0, c₀, a⟩
      ¬ (Λ.concreteLevel (.done ()) (fun _ => .done ()) (fun _ _ => c.claim) ext {0} ε₁ εζ εq
        (fun _ p => p.final m c) A pr).Knowledge fun _ _ => False := by
  refine ⟨∑ b, coef n (fold (Linear.claim ⟨y, 0, 0, a⟩).weight fun j => (f j : K[X])) b * a b, fun hk => ?_⟩
  have hF : 2 < Fintype.card F := by
    rw [card_eq_pow_finrank (K := K), h3]
    exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left (Fintype.one_lt_card (α := K)) 3)
  obtain ⟨v, hv⟩ := not_forall.1 (mt Submodule.eq_top_iff'.2 Λ.proper)
  set c : Linear F Λ.w Λ.l n := ⟨y, 0, ∑ b, coef n (fold (Linear.claim ⟨y, 0, 0, a⟩).weight
    fun j => (f j : K[X])) b * a b, a⟩
  have cm := familyLast_complete Λ h3 (Off := {0}) rfl ε₁ εζ εq (π := .done ()) (cl := fun _ => c.claim) f
    (show _ + _ = (0 : F) from CharTwo.add_self_eq_zero _)
  refine (Small.meet (P := Outcome.accept) ?_ ?_ hk).elim fun o q => (q.2 q.1).elim fun _ e => e.2
  · refine fun U => ⟨h.1, ⟨0⟩, fun _ _ _ => ⟨h.2.1, ⟨⟨v, by simpa using hv⟩⟩, fun _ _ =>
      ⟨h.2.2, ⟨fun q => ⟨_, (hs q).choose_spec⟩, 0⟩, fun _ => ?_⟩⟩⟩
    apply Small.bind
    swap
    · trivial
    intro p
    apply Small.bind
    · exact fun _ => trivial
    apply Small.bind
    exacts [fun _ => trivial, small_sumcheck hF _]
  · refine (Proto.complete_bind (Λ.proto {0} ε₁ εζ εq (.done ())) _).2 (cm.mono fun p hp =>
      (Proto.complete_bind (p.final m c) _).2 ?_)
    have := hp.2 fun _ => zero_ne_one
    exact ((familyLast_final Λ p c hm hn hH hp.1).2 this.2).mono fun _ q => ⟨this.1, q⟩

theorem small_twoWords {F : Type} [Field F] [Fintype F] (h : 2 < Fintype.card F) : ∀ n (c : F), Small (twoWords n c)
  | 0, _ => trivial
  | n + 1, _ => fun _ => ⟨(div_lt_one (by exact_mod_cast Fintype.card_pos)).2 (by exact_mod_cast h), ⟨0⟩,
      fun _ => by apply Small.bind; exacts [fun _ => trivial, small_twoWords h n _]⟩

/-- The same for the verifier of the recursive theorems, which refuses `ζ` on the plane and sends two words a round; here `εζ` must be below 1/2. -/
theorem refusing_not_free {K F Pos Wit : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K]
    [Fintype K] [Fintype F] [CharP F 2] [Fintype Pos] {Dom : Finset K} (Λ : Level K F Pos Dom)
    (h3 : finrank K F = 3) (hs : ∀ q, (Λ.str q).Nonempty) {m n : ℕ} (hm : Λ.w ≤ 2 ^ m)
    (hn : 2 ^ Λ.l * Λ.H + max Λ.r (3 * 2 ^ Λ.l - 1) ≤ 2 ^ (Λ.l + n)) (hH : 0 < Λ.H)
    {ε₁ εζ εq : ℝ≥0} (h : ε₁ < 1 ∧ εζ < 1 / 2 ∧ εq < 1) (y : Fin Λ.w → F) (a : (Fin n → Bool) → F)
    (ext : Unit → Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H → Option Wit)
    (A : Solver (2 ^ Λ.l * Λ.H) Λ.r Dom (Fin Λ.w) Unit) (pr : Projection K Λ.H)
    (f : Table K (Fin Λ.w × (Fin Λ.l → Bool)) Λ.H) :
    ∃ c₀, let c : Linear F Λ.w Λ.l n := ⟨y, 0, c₀, a⟩
      ¬ (refusing Λ (.done ()) (fun _ => .done ()) (fun _ _ => c.claim) ext ε₁ εζ εq
        (fun _ p => finalTwoWords p m c) A pr).Knowledge fun _ _ => False := by
  refine ⟨∑ b, coef n (fold (Linear.claim ⟨y, 0, 0, a⟩).weight fun j => (f j : K[X])) b * a b, ?_⟩
  intro c hk
  have hF : 2 < Fintype.card F := by
    rw [card_eq_pow_finrank (K := K), h3]
    exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left (Fintype.one_lt_card (α := K)) 3)
  have off : ∀ {Ch : Type} [Fintype Ch] [Nonempty Ch] {bad : Ch → Prop}, Pr bad < 1 → ∃ x, ¬ bad x :=
    fun b => not_forall.1 fun q => by
      rw [Pr, filter_true_of_mem fun c _ => q c, card_univ,
        div_self (Nat.cast_pos.2 Fintype.card_pos).ne'] at b
      exact lt_irrefl _ b
  obtain ⟨⟨⟨_, rfl⟩, U⟩, cm⟩ := familyLast_complete Λ h3 (Off := {0}) rfl ε₁ εζ εq (π := .done ())
    (cl := fun _ => c.claim) f (show _ + _ = (0 : F) from CharTwo.add_self_eq_zero _)
  obtain ⟨b1, p1, k1⟩ := hk U
  obtain ⟨ans, a1⟩ := off (p1.trans_lt (by exact_mod_cast h.1))
  obtain ⟨g, hh, cm⟩ := cm ans
  obtain ⟨b2, p2, k2⟩ := k1 ans a1 g hh
  obtain ⟨ζ, z1, z2⟩ : ∃ ζ, ¬ b2 ζ ∧ ζ ∉ Λ.plane := by
    obtain ⟨v, hv⟩ := not_forall.1 (mt Submodule.eq_top_iff'.2 Λ.proper)
    by_contra q
    push Not at q
    have c1 : #(univ.filter fun x => ¬ b2 x) ≤ #(univ.filter b2) := card_le_card_of_injOn (· + v) (fun x hx => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      exact by_contra fun n => hv ((Λ.plane.add_mem_iff_right (q x hx)).1 (q _ n))) fun _ _ _ _ => add_right_cancel
    have c2 := card_filter_add_card_filter_not (s := (univ : Finset F)) b2
    have c3 : (Fintype.card F : ℝ) ≤ 2 * #(univ.filter b2) := by
      rw [← card_univ, ← c2]; exact_mod_cast by convert Nat.add_le_add_left c1 _; exact two_mul _
    have c4 : (εζ : ℝ) < 1 / 2 := by exact_mod_cast h.2.1
    rw [Pr, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at p2
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    nlinarith
  obtain ⟨g₂, cm⟩ := cm ⟨ζ, by simpa using z2⟩
  obtain ⟨b3, p3, k3⟩ := k2 ζ z1 g₂
  have : Nonempty ((∀ q, Λ.str q) × F) := ⟨fun q => ⟨_, (hs q).choose_spec⟩, 0⟩
  obtain ⟨x, x1⟩ := off (p3.trans_lt (by exact_mod_cast h.2.2))
  have t := (cm x).2 fun _ => zero_ne_one
  obtain ⟨o, o1, o2⟩ := Small.meet (by apply Small.bind; exacts [fun _ => trivial, small_twoWords hF _ _])
    (finalTwoWords_complete Λ _ c hm hn hH (cm x).1 t.2) ((Proto.rbr_bind _ _).1 (k3 x x1))
  exact (o2 ⟨z2, t.1, o1⟩).elim fun _ e => e.2

/-- Fields of `2^64` and `2^192` elements and a level of each shape exist. -/
theorem recursive_exists (w l H r t m : ℕ) (h : t * m ≤ 2 ^ 64) : ∃ (K F : Type) (_ : Field K) (_ : Field F)
    (_ : Algebra K F) (_ : Algebra (ZMod 2) K) (_ : Fintype K) (_ : Fintype F) (_ : CharP F 2) (Dom : Finset K)
    (Λ : Level K F (Fin (r + 1) × Bool × Fin 64) Dom), Fintype.card K = 2 ^ 64 ∧ finrank K F = 3 ∧
      (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, w, l, H, r, t) ∧ #Dom = t * m ∧ ∀ q, #(Λ.str q) = m := by
  let K := GaloisField 2 64
  let F := FiniteField.Extension K 2 3
  have fK : Fintype K := Fintype.ofFinite _
  have fF : Fintype F := Fintype.ofFinite _
  have c2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap K F).injective 2
  have hK : Fintype.card K = 2 ^ 64 := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 64 (by norm_num)]
  have h3 : finrank K F = 3 := FiniteField.finrank_extension _ _ _
  obtain ⟨Dom, Λ, e⟩ := familyLast_exists h3 hK w l H r t m h
  exact ⟨K, F, _, _, _, _, fK, fF, c2, Dom, Λ, hK, h3, e⟩

/-- The premise `hc` can be met with the table itself as witness: a bare linear claim. -/
theorem familyLast_premise {K F Pos : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K]
    [Fintype F] [Fintype Pos] {Dom : Finset K} (Λ : Level K F Pos Dom) :
    (Λ.inClear (.send (Claim F Λ.w Λ.l) .done) (fun _ => .done ()) (fun c _ => c) fun _ f => some f).Knowledge
      fun c f => c.err (fold c.weight fun j => (f j : K[X])) = 0 := fun _ _ h => ⟨_, rfl, h⟩

/-- The leaf with no premise left: a bare linear claim as statement, the merged claim checked directly. -/
theorem leaf_closed {B K F Pos Col : Type} [Field B] [Field K] [Field F] [Algebra B K] [Algebra K F]
    [Algebra B F] [IsScalarTower B K F] [Algebra (ZMod 2) K] [Fintype B] [Fintype F] [CharP F 2]
    [Fintype Pos] {Dom : Finset B} (hB : Fintype.card B = 2 ^ 16) (h8 : finrank B F = 8)
    {w H r t As a b c : ℕ} (hx : (w, H, r, t, As, a, b, c) ∈ leafRows) (Λ : Leaf B K F Pos Dom w H r t)
    (hn : #Dom = t * 2048) (hm : ∀ q, #(Λ.str q) = 2048) (off : Col → K) (row : Col → Fin w → B)
    (A : Solver (2 ^ 4 * H) r Dom (Fin w) Unit) (pr : Projection B H) (P : Proto.Prover _) :
    let Rel := fun (st : End F w) (f : Table B ((Fin w × Unit) × (Fin 4 → Bool)) H) =>
      fold (fun j => st.y j.1.1 * st.y' j.2) (fun j => (f j : B[X])) ∈ st.adm
    (Λ.proto (fun _ => off) (fun _ => row) .done id (1 / 2 ^ a) (1 / 2 ^ b) (1 / 2 ^ c)
      (fun _ p => .done (p.merged p.o)) A pr).failure
      (fun o => o.accept → ∃ f ∈ o.extracted, Rel o.st f) P ≤ 1 / 2 ^ a + 1 / 2 ^ b + 1 / 2 ^ c := by
  intro Rel
  have kn := leaf_rows hB h8 hx Λ hn hm (fun _ => off) (fun _ => row) (π := .done) (cl := id)
    (Rel := Rel) (fun _ _ h q => h (by simpa only [id] using q)) (later := fun _ p => .done (p.merged p.o)) (fun _ _ _ _ => id) A pr
  refine rbr_sum kn (fun _ _ => ?_) P
  have x : (0 : ℝ) ≤ 1 / 2 ^ a := by positivity
  have y : (0 : ℝ) ≤ 1 / 2 ^ b := by positivity
  have z : (0 : ℝ) ≤ 1 / 2 ^ c := by positivity
  refine ⟨?_, fun _ _ _ => ⟨?_, fun _ _ => ⟨?_, fun _ => ?_⟩⟩⟩
  on_goal 4 => show (0 : ℝ) ≤ _
  all_goals push_cast
  all_goals linarith
end TowerLevels
