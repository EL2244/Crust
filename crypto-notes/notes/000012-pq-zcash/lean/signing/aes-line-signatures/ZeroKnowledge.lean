import RoundChallengeBounds
/-! Zero knowledge for all challenges (Lemma 6), when every announced coefficient but the last has a mask of its own. -/
open Finset
namespace Line
set_option linter.unusedSectionVars false

lemma fibre_card {M N : Type} [AddGroup M] [AddCommGroup N] [Finite M] [Finite N] (Φ : M → N)
    (h : ∀ δ, ∃ t, ∀ v, Φ (v + t) = Φ v + δ) (n : N) :
    {v | Φ v = n}.ncard * Nat.card N = Nat.card M := by
  classical
  choose t ht using h
  rw [← Nat.card_coe_set_eq, ← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective (fun p => p.1.1 + t p.2) ⟨?_, fun v => ?_⟩)
  · rintro ⟨⟨a, ha⟩, δ⟩ ⟨⟨b, hb⟩, ε⟩ e
    have e' := congrArg Φ e
    simp only [ht, show Φ a = n from ha, show Φ b = n from hb, add_right_inj] at e'
    subst e'
    simpa using e
  · refine ⟨⟨⟨v - t (Φ v - n), ?_⟩, Φ v - n⟩, by simp⟩
    have := ht (Φ v - n) (v - t (Φ v - n))
    rw [sub_add_cancel] at this
    show Φ _ = n
    rw [← sub_eq_iff_eq_add] at this
    rw [← this]; abel

variable {F E L I Mk κ τ : Type} [Field F] [Field E] [AddCommGroup L] [Algebra F E]
  [CharP F 2] [CharP E 2] [Fintype Mk] [Fintype κ] [Fintype τ]

lemma frob_inj (i : ℕ) : Function.Injective fun a : E => a ^ 2 ^ i := fun a b h =>
  (iterateFrobenius E 2 i).injective (by simpa [iterateFrobenius_def] using h)

namespace Par
variable {S : Par F E L I Mk κ τ} (ρ : Rel S)
local notation "V" => Cont F E I Mk

/-- every exponent of J below d is the lower end of exactly one mask edge -/
structure Up (S : Par F E L I Mk κ τ) : Prop where
  inj : Function.Injective S.lo
  sur : ∀ j ∈ S.J, j ≠ S.d → ∃ m, S.lo m = j

/-- coins (r, mu, u) ↦ (v, R, A_(lo m)) -/
noncomputable def wire (W : I → F) (g : E × E) (al : E) (x : τ → F) (c : (τ → V) × (E × E) × (Mk → E)) :
    (τ → V) × (E × E) × (Mk → E) :=
  (fun e => c.1 e + x e • ((W, c.2.2), c.2.1), S.G g ((W, c.2.2), c.2.1),
    fun m => A ρ al (S.mB c.1) (S.mM c.1) W c.2.2 (S.lo m))

variable [Finite F] [Finite E] [Finite L] [Finite I]
/-- **Zero knowledge, bijection**: any witness, any challenges (D = 0 included) -/
theorem wire_bij (hU : S.Up) (W g al x) : Function.Bijective (wire ρ W g al x) := by
  refine Finite.injective_iff_bijective.1 ?_
  rintro ⟨r, μ, u⟩ ⟨r', μ', u'⟩ e
  simp only [wire, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hB := congrArg S.mB e1
  rw [merge_B, merge_B, add_left_inj] at hB
  have hu : ∀ n m, S.lo m = n → u m = u' m := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rintro m rfl
    have h := congrFun e3 m
    have s1 : univ.filter (S.lo · = S.lo m) = {m} := by ext; simp [hU.inj.eq_iff]
    have s2 : ∑ m' with S.lo m' + 2 ^ S.tw m' = S.lo m, S.mM r m' ^ 2 ^ S.tw m' =
        ∑ m' with S.lo m' + 2 ^ S.tw m' = S.lo m, S.mM r' m' ^ 2 ^ S.tw m' :=
      sum_congr rfl fun m' hm => by
        have q := congrArg (S.mM · m') e1
        simp only [merge_M] at q
        rw [ih _ ((mem_filter.1 hm).2 ▸ Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) m' rfl,
          add_left_inj] at q
        rw [q]
    rw [hB] at h
    simp only [A, s1, s2, sum_singleton, add_right_inj, add_left_inj] at h
    exact frob_inj _ h
  obtain rfl : u = u' := funext fun m => hu _ m rfl
  obtain rfl : μ = μ' := by simpa only [G_apply, add_left_inj] using e2
  obtain rfl : r = r' := funext fun e => by simpa only [add_left_inj] using congrFun e1 e
  rfl

/-- prover messages (R, P, A on J) -/
abbrev Msg (S : Par F E L I Mk κ τ) := (E × E) × (τ → L) × (S.J → E)
def ext (a : S.J → E) (j : ℕ) : E := if h : j ∈ S.J then a ⟨j, h⟩ else 0

variable (g : E × E) (c2 : E × E → E × L) (c3 : S.Msg → τ → F)
/-- real view when (al,γ) = c2 R and x = c3 (R,P,A) are ANY functions of earlier messages -/
noncomputable def view (W : I → F) (c : (τ → V) × (E × E) × (Mk → E)) : S.Msg × (τ → V) :=
  let U : V := ((W, c.2.2), c.2.1)
  let R := S.G g U
  let M : S.Msg := (R, fun e => S.G' (c2 R).2 (S.G g (c.1 e)),
    fun j => A ρ (c2 R).1 (S.mB c.1) (S.mM c.1) W c.2.2 j)
  (M, fun e => c.1 e + c3 M e • U)
def AccV (M : S.Msg) (v : τ → V) : Prop :=
  Acc ρ g (c2 M.1).1 (c2 M.1).2 (c3 M) M.1 M.2.1 (ext M.2.2) v

lemma Acc_ext {al γ x R P v} (a : ℕ → E) :
    Acc ρ g al γ x R P (ext fun j : S.J => a j) v ↔ Acc ρ g al γ x R P a v := by
  unfold Acc
  rw [sum_congr (g := fun j => a j * S.Dx x ^ (S.d - j)) rfl fun j hj => by rw [ext, dif_pos hj]]

/-- **Zero knowledge, view**: coins ↦ view is a bijection onto the accepting views (a witness-free set) -/
theorem view_bij (hU : S.Up) (W) (hW : Valid ρ W) :
    Set.BijOn (view ρ g c2 c3 W) Set.univ {w | AccV ρ g c2 c3 w.1 w.2} := by
  refine ⟨fun c _ => (Acc_ext ρ g _).2 (complete ρ _ _ _ _ c.1 ((W, c.2.2), c.2.1) hW),
    fun c _ c' _ e => ?_, ?_⟩
  · have e1 := congrArg Prod.fst e
    have eR : S.G g ((W, c.2.2), c.2.1) = S.G g ((W, c'.2.2), c'.2.1) := congrArg Prod.fst e1
    refine (wire_bij ρ hU W g (c2 (view ρ g c2 c3 W c).1.1).1 (c3 (view ρ g c2 c3 W c).1)).1 ?_
    conv_rhs => rw [e1]
    exact Prod.ext (congrArg Prod.snd e) (Prod.ext eR
      (funext fun m => congrFun (congrArg (·.2.2) e1) ⟨_, S.hlo m⟩))
  · rintro ⟨⟨R, P, a⟩, v⟩ ⟨h1, h2⟩
    obtain ⟨c, hc⟩ := (wire_bij ρ hU W g (c2 R).1 (c3 (R, P, a))).2 (v, R, fun m => a ⟨_, S.hlo m⟩)
    simp only [wire, Prod.mk.injEq] at hc
    obtain ⟨e1, e2, e3⟩ := hc
    obtain ⟨k1, k2⟩ := complete ρ g (c2 R).1 (c2 R).2 (c3 (R, P, a)) c.1 ((W, c.2.2), c.2.1) hW
    simp only [e1, e2] at k1 k2 h1 h2
    have hlow : ∀ j ∈ S.J.erase S.d, A ρ (c2 R).1 (S.mB c.1) (S.mM c.1) W c.2.2 j = ext a j := by
      intro j hj
      obtain ⟨m, rfl⟩ := hU.sur j (mem_erase.1 hj).2 (mem_erase.1 hj).1
      rw [ext, dif_pos (S.hlo m)]; exact congrFun e3 m
    rw [h2, ← add_sum_erase _ _ S.hd, ← add_sum_erase _ _ S.hd,
      sum_congr rfl fun j hj => by rw [← hlow j hj]] at k2
    simp only [add_left_inj, Nat.sub_self, pow_zero, mul_one] at k2
    have hM : (view ρ g c2 c3 W c).1 = (R, P, a) := by
      simp only [view, e2, Prod.mk.injEq, true_and]
      refine ⟨funext fun e => (k1 e).symm.trans (by rw [congrFun e1 e]; exact h1 e), funext fun j => ?_⟩
      by_cases q : j.1 = S.d
      · rw [q, ← k2, ext, dif_pos S.hd]; congr 1; exact Subtype.ext q.symm
      · rw [hlow j (mem_erase.2 ⟨q, j.2⟩), ext, dif_pos j.2]
    refine ⟨c, trivial, Prod.ext hM ?_⟩
    show (fun e => c.1 e + c3 (view ρ g c2 c3 W c).1 e • _) = v
    rw [hM]; exact e1

/-- **Zero knowledge, fibres**: over every (R,P,A) lie exactly |V|^τ / (|L|^τ |E|) accepting openings, so
"uniform (R,P,A), then uniform v in the fibre" is the uniform law on accepting views -/
theorem fibre (hU : S.Up) [Nonempty Mk] [Nonempty τ] (hs : ∀ γ, Function.Surjective (S.G' γ)) (M : S.Msg) :
    {v | AccV ρ g c2 c3 M v}.ncard * Nat.card ((τ → L) × E) = Nat.card (τ → V) := by
  classical
  obtain ⟨m0, -, hm⟩ := exists_max_image univ S.lo univ_nonempty
  have h0 : S.lo m0 + 2 ^ S.tw m0 = S.d := by
    by_contra c
    obtain ⟨m, e⟩ := hU.sur _ (S.hhi m0) c
    exact absurd (hm m (mem_univ _)) (e ▸ (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)).not_ge)
  obtain ⟨e0⟩ := ‹Nonempty τ›
  rw [← fibre_card (fun v : τ → V => ((fun e => S.G' (c2 M.1).2 (S.G g (v e) + c3 M e • M.1),
    Z ρ (c2 M.1).1 (S.mB v) (S.mM v) (S.Dx (c3 M))) : (τ → L) × E)) ?_
    (M.2.1, ∑ j ∈ S.J, ext M.2.2 j * S.Dx (c3 M) ^ (S.d - j))]
  · simp only [AccV, Acc, Prod.mk.injEq, funext_iff]
  rintro ⟨δ, ε⟩
  obtain ⟨η, hη⟩ := (Finite.injective_iff_surjective.1 (frob_inj (E := E) (S.tw m0))) ε
  choose w w1 using hs (c2 M.1).2
  set k : τ → Mk → E := Pi.single e0 (Pi.single m0 (η / S.b e0)) with hk
  refine ⟨fun e => ((0, k e), w (δ e) - S.G g ((0, k e), 0)), fun v => Prod.ext (funext fun e => ?_) ?_⟩
  · have : S.G g ((0, k e), w (δ e) - S.G g ((0, k e), 0)) = w (δ e) := by simp [G_apply]
    simp only [Pi.add_apply, map_add, this, Prod.fst_add]
    rw [w1]; abel
  · have b0 : S.b e0 ≠ 0 := S.hb.ne_zero e0
    have q1 : ∀ t : τ → E × E, S.mB (v + fun e => ((0, k e), t e)) = S.mB v := fun t => by
      funext j; simp [mB]
    have q2 : ∀ (t : τ → E × E) m, S.mM (v + fun e => ((0, k e), t e)) m =
        S.mM v m + (Pi.single m0 η : Mk → E) m := fun t m => by
      simp only [mM, Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, sum_add_distrib, add_right_inj]
      rw [sum_eq_single e0 (fun e _ he => by simp [hk, he]) (by simp)]
      by_cases c : m = m0
      · subst c; simp [hk]; field_simp
      · simp [hk, c]
    simp only [Z, q1, q2, Prod.snd_add, add_pow_char_pow, add_mul, sum_add_distrib, add_assoc,
      add_right_inj]
    rw [sum_eq_single m0 (fun m _ c => by simp [c]) (by simp), h0]
    simpa using hη
end Par

/-- line salt: (r_e, b) ↦ (opened salts, b) is a bijection, for x depending on anything but the salts ... -/
theorem salt_bij {F M τ : Type} [Field F] [AddCommGroup M] [Module F M] (x : τ → F) :
    Function.Bijective fun c : (τ → M) × M => ((fun e => c.1 e + x e • c.2), c.2) :=
  Function.bijective_iff_has_inverse.2 ⟨fun c => (fun e => c.1 e - x e • c.2, c.2),
    fun _ => by simp, fun _ => by simp⟩
/-- ... and given the opened salt s at x, the salt at x' ≠ x is a bijective function of b -/
theorem salt_hidden {F M : Type} [Field F] [AddCommGroup M] [Module F M] (s : M) {x x' : F} (h : x' ≠ x) :
    Function.Bijective fun b : M => (s - x • b) + x' • b := by
  have e : ∀ b : M, (s - x • b) + x' • b = s + (x' - x) • b := fun b => by module
  simp only [e]
  exact Function.bijective_iff_has_inverse.2 ⟨fun m => (x' - x)⁻¹ • (m - s),
    fun _ => by simp [inv_smul_smul₀ (sub_ne_zero.2 h)], fun _ => by simp [smul_inv_smul₀ (sub_ne_zero.2 h)]⟩
#print axioms salt_bij
#print axioms salt_hidden
#print axioms Par.wire_bij
#print axioms Par.view_bij
#print axioms Par.fibre
end Line
