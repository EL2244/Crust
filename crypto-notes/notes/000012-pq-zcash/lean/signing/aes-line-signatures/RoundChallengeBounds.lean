import LineProtocol
/-! The per-round challenge bounds as counting statements. -/
open Polynomial Finset
namespace Line
set_option linter.unusedSectionVars false

lemma nc_union {α β : Type} [Finite α] (T : Finset β) (p : β → α → Prop) (k : ℕ)
    (h : ∀ t ∈ T, {a | p t a}.ncard ≤ k) : {a | ∃ t ∈ T, p t a}.ncard ≤ T.card * k := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T ht ih =>
    have : {a | ∃ t' ∈ insert t T, p t' a} = {a | p t a} ∪ {a | ∃ t ∈ T, p t a} := by ext; simp
    rw [this, card_insert_of_notMem ht]
    have h1 := h t (by simp)
    have h2 := ih fun t ht => h t (by simp [ht])
    refine (Set.ncard_union_le _ _).trans (by rw [add_mul]; omega)

lemma nc_roots {E : Type} [Field E] {p : E[X]} (hp : p ≠ 0) {n : ℕ} (hn : p.natDegree ≤ n) :
    ∃ T : Finset E, T.card ≤ n ∧ ∀ x, p.eval x = 0 → x ∈ T := by
  classical
  exact ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hn),
    fun x hx => by simp [hp, hx]⟩

lemma half {α β : Type} [DecidableEq β] (s : Finset (α × α)) (f : α × α → β)
    (h : ∀ a ∈ s, a.swap ∈ s ∧ a.1 ≠ a.2 ∧ f a.swap = f a) : 2 * (s.image f).card ≤ s.card := by
  refine mul_card_image_le_card s 2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
  obtain ⟨h1, h2, h3⟩ := h a ha
  exact one_lt_card.2 ⟨a, by simp [ha], a.swap, by simp [h1, h3], fun e => h2 (congrArg Prod.fst e)⟩

/-- sparse polynomial with a nonzero coefficient -/
lemma sparse {E ι : Type} [Field E] [Fintype ι] (ex : ι → ℕ) (c : ι → E) (k0 : ι) (h0 : c k0 ≠ 0)
    (hi : ∀ k, ex k = ex k0 → k = k0) (n : ℕ) (hn : ∀ k, ex k ≤ n) :
    ∃ T : Finset E, T.card ≤ n ∧ ∀ x, ∑ k, x ^ ex k * c k = 0 → x ∈ T := by
  classical
  have hp : (∑ k, monomial (ex k) (c k) : E[X]) ≠ 0 := fun e => h0 <| by
    have := congrArg (coeff · (ex k0)) e
    simp only [finset_sum_coeff, coeff_monomial, coeff_zero] at this
    rwa [sum_eq_single k0 (fun k _ hk => if_neg fun e => hk (hi k e)) (by simp), if_pos rfl] at this
  obtain ⟨T, h1, h2⟩ := nc_roots hp (natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_monomial_le _).trans (hn k))
  exact ⟨T, h1, fun x hx => h2 x (by simpa [eval_finset_sum, mul_comm] using hx)⟩

variable {F E L I Mk κ τ : Type} [Field F] [Field E] [AddCommGroup L] [Algebra F E]
  [CharP F 2] [CharP E 2] [Fintype Mk] [Fintype κ] [Fintype τ]
namespace Par
variable {S : Par F E L I Mk κ τ} (ρ : Rel S)
local notation "V" => Cont F E I Mk

def Slope (Λ : Set (τ × F × V)) (U : V) : Prop :=
  ∃ e x v x' v', (e, x, v) ∈ Λ ∧ (e, x', v') ∈ Λ ∧ x ≠ x' ∧ U = (x + x')⁻¹ • (v + v')
def badRound1 (S : Par F E L I Mk κ τ) (Λ : Set (τ × F × V)) (g : E × E) : Prop :=
  (∃ U U', Slope Λ U ∧ Slope Λ U' ∧ U ≠ U' ∧ S.G g (U + U') = 0) ∨
    ∃ e x v v', (e, x, v) ∈ Λ ∧ (e, x, v') ∈ Λ ∧ v ≠ v' ∧ S.G g (v + v') = 0
def badRound2 (Λ : Set (τ × F × V)) (g R : E × E) (al : E) (γ : L) : Prop :=
  (∃ e x v x' v', (e, x, v) ∈ Λ ∧ (e, x', v') ∈ Λ ∧ S.G g (v + v') + (x + x') • R ≠ 0 ∧
      S.G' γ (S.G g (v + v') + (x + x') • R) = 0) ∨
    ∃ U, Slope Λ U ∧ ¬ Valid ρ U.1.1 ∧ S.G g U = R ∧ Cs ρ al U.1.1 = 0
def badRound3 (Key : V → Prop) (Λ : Set (τ × F × V)) (g R : E × E) (al : E) (γ : L) (P : τ → L)
    (Ac : ℕ → E) (x : τ → F) : Prop :=
  (∃ v : τ → V, (∀ e, (e, x e, v e) ∈ Λ) ∧ Acc ρ g al γ x R P Ac v) ∧ ¬ ∃ U, Slope Λ U ∧ Key U

open Classical in
/-- ordered pairs of distinct elements of one tree (twice P) -/
noncomputable def pairs (Λ : Finset (τ × F × V)) := (Λ ×ˢ Λ).filter fun a => a.1.1 = a.2.1 ∧ a.1 ≠ a.2
lemma mem_pairs {Λ : Finset (τ × F × V)} {a} :
    a ∈ pairs Λ ↔ (a.1 ∈ Λ ∧ a.2 ∈ Λ) ∧ a.1.1 = a.2.1 ∧ a.1 ≠ a.2 := by simp [pairs]

lemma pairs_le (Λ : Finset (τ × F × V)) (n : ℕ) (h : ∀ e, {a | a ∈ Λ ∧ a.1 = e}.ncard ≤ n) :
    (pairs Λ).card ≤ 2 * (Fintype.card τ * n.choose 2) := by
  classical
  have : pairs Λ ⊆ univ.biUnion fun e => (Λ.filter (·.1 = e)).offDiag := fun a ha => by
    rw [mem_pairs] at ha
    simp only [mem_biUnion, mem_offDiag, mem_filter]
    exact ⟨a.1.1, mem_univ _, ⟨ha.1.1, rfl⟩, ⟨ha.1.2, ha.2.1.symm⟩, ha.2.2⟩
  refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ (2 * n.choose 2) fun e _ => ?_).trans
    (le_of_eq (by rw [card_univ]; ring)))
  have h1 := h e
  rw [← coe_filter, Set.ncard_coe_finset] at h1
  rw [offDiag_card, ← Nat.mul_sub_one, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  exact Nat.mul_le_mul h1 (by omega)

lemma ne_add {M : Type} (F : Type) [Field F] [CharP F 2] [AddCommGroup M] [Module F M] {v w : M} :
    v + w = 0 ↔ v = w :=
  ⟨fun e => by rw [← add_zero v, ← two F w, ← add_assoc, e, zero_add], fun e => e ▸ two F v⟩

variable [Finite E]
/-- the identity along a line fixes the coefficients A_j -/
theorem A_unique (hE : S.d < Nat.card E) (al q p W u) (a : ℕ → E) (h : ∀ D, Z ρ al (q + D • emb W)
    (fun m => p m + D * u m) D = Cs ρ al W * D ^ S.d + ∑ j ∈ S.J, a j * D ^ (S.d - j)) :
    ∀ j ∈ S.J, a j = A ρ al q p W u j := fun j hj => by
  by_contra c
  obtain ⟨T, t1, t2⟩ := sparse (ι := S.J) (fun j => S.d - j.1) (fun j => a j - A ρ al q p W u j) ⟨j, hj⟩
    (sub_ne_zero.2 c) (fun k e => Subtype.ext (by have := S.hJ j hj; have := S.hJ _ k.2; simp at e ⊢; omega))
    S.d fun _ => Nat.sub_le ..
  refine (hE.trans_le ?_).not_ge t1
  rw [← Set.ncard_univ, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard fun D _ => t2 D ?_
  have := add_left_cancel ((h D).symm.trans (Z_line ρ al q p W u D))
  rw [← sub_eq_zero, ← sum_sub_distrib, ← sum_coe_sort] at this
  exact (sum_congr rfl fun _ _ => by ring).trans this
lemma G_kill (v : V) (hv : v ≠ 0) : {g | S.G g v = 0}.ncard ≤ S.n ^ 2 := by
  classical
  by_cases h1 : v.1 = 0
  · have : {g | S.G g v = 0} = ∅ := Set.eq_empty_of_forall_notMem fun g hg =>
      hv (Prod.ext h1 (by simpa [G_apply, h1, Prod.ext_iff] using hg))
    simp [this]
  obtain ⟨k0, hk⟩ := Function.ne_iff.1 (show S.Y v.1 ≠ 0 from fun e => h1 (S.hY (by simpa using e)))
  have : ∀ m : E, ∃ T : Finset E, T.card ≤ S.n ∧
      ∀ g, m + ∑ k : Fin S.n, g ^ (k.1 + 1) * S.Y v.1 k = 0 → g ∈ T := fun m => by
    obtain ⟨T, h1, h2⟩ := sparse (ι := Fin (S.n + 1)) (·.1) (Fin.cons m (S.Y v.1)) k0.succ
      (by simpa using hk) (fun k e => Fin.ext e) S.n fun k => Nat.le_of_lt_succ k.2
    exact ⟨T, h1, fun g hg => h2 g (by simpa [Fin.sum_univ_succ] using hg)⟩
  obtain ⟨T1, a1, b1⟩ := this v.2.1
  obtain ⟨T2, a2, b2⟩ := this v.2.2
  refine (Set.ncard_le_ncard (t := ↑(T1 ×ˢ T2)) fun g hg => ?_).trans ?_
  · simp only [Set.mem_setOf_eq, G_apply, Prod.ext_iff] at hg
    exact mem_coe.2 (mem_product.2 ⟨b1 _ hg.1, b2 _ hg.2⟩)
  · rw [Set.ncard_coe_finset, card_product, sq]; exact Nat.mul_le_mul a1 a2

/-- **Round 1**: at most C(P+1,2) n^2 of the |E|^2 challenges -/
theorem round1 (Λ : Finset (τ × F × V)) (P : ℕ) (hP : (pairs Λ).card ≤ 2 * P) :
    {g | S.badRound1 Λ g}.ncard ≤ (P + 1).choose 2 * S.n ^ 2 := by
  classical
  set f : (τ × F × V) × (τ × F × V) → V := fun a =>
    (if a.1.2.1 = a.2.2.1 then 1 else (a.1.2.1 + a.2.2.1)⁻¹) • (a.1.2.2 + a.2.2.2) with hf
  have h1 := half (pairs Λ) f fun a ha => by
    rw [mem_pairs] at ha
    exact ⟨mem_pairs.2 ⟨ha.1.symm, ha.2.1.symm, ha.2.2.symm⟩, ha.2.2, by
      simp only [hf, Prod.fst_swap, Prod.snd_swap, add_comm, eq_comm]⟩
  set T := insert 0 ((pairs Λ).image f) with hT
  have h2 : T.card ≤ P + 1 := (card_insert_le _ _).trans (by omega)
  have h3 := half T.offDiag (fun a => a.1 + a.2) fun a ha => by
    rw [mem_offDiag] at ha
    exact ⟨mem_offDiag.2 ⟨ha.2.1, ha.1, ha.2.2.symm⟩, ha.2.2, add_comm _ _⟩
  have h4 : (T.offDiag.image fun a => a.1 + a.2).card ≤ (P + 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos, mul_comm]
    rw [offDiag_card, ← Nat.mul_sub_one] at h3
    exact h3.trans (Nat.mul_le_mul h2 (by omega))
  have hs : ∀ U, Slope (Λ : Set (τ × F × V)) U → U ∈ T := by
    rintro _ ⟨e, x, v, x', v', a, b, c, rfl⟩
    exact mem_insert_of_mem (mem_image.2 ⟨((e, x, v), (e, x', v')),
      mem_pairs.2 ⟨⟨a, b⟩, rfl, by simp [c]⟩, by simp [hf, c]⟩)
  refine le_trans (Set.ncard_le_ncard fun g hg => ?_) ((nc_union _ (fun t g => S.G g t = 0) _
    fun t ht => G_kill t ?_).trans (Nat.mul_le_mul_right _ h4))
  · rcases hg with ⟨U, U', a, b, c, e⟩ | ⟨e, x, v, v', a, b, c, h⟩
    · exact ⟨_, mem_image.2 ⟨(U, U'), mem_offDiag.2 ⟨hs _ a, hs _ b, c⟩, rfl⟩, e⟩
    · refine ⟨_, mem_image.2 ⟨(v + v', 0), mem_offDiag.2 ⟨mem_insert_of_mem (mem_image.2
        ⟨((e, x, v), (e, x, v')), mem_pairs.2 ⟨⟨a, b⟩, rfl, by simp [c]⟩, by simp [hf]⟩),
        mem_insert_self _ _, fun e => c ((ne_add F).1 e)⟩, add_zero _⟩, h⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
    exact fun e => (mem_offDiag.1 ha).2.2 ((ne_add F).1 e)

lemma slope_uniq {Λ g U U'} (h : ¬ S.badRound1 Λ g) (a : Slope Λ U) (b : Slope Λ U')
    (e : S.G g U = S.G g U') : U = U' := by
  by_contra c
  exact h (.inl ⟨U, U', a, b, c, by rw [map_add, e, two F]⟩)

/-- **Round 2**: challenge c gives γ (injectively) and al (fibres ≤ f); they may be correlated -/
theorem round2 {C : Type} [Finite C] (γ : C → L) (hγ : Function.Injective γ) (al : C → E) (f : ℕ)
    (hal : ∀ a, {c | al c = a}.ncard ≤ f) (Λ : Finset (τ × F × V)) (P : ℕ)
    (hP : (pairs Λ).card ≤ 2 * P) (g R) (h1 : ¬ S.badRound1 Λ g) :
    {c | badRound2 ρ Λ g R (al c) (γ c)}.ncard ≤ P + (S.s - 1) * f := by
  classical
  refine (Set.ncard_union_le _ _).trans (add_le_add ?_ ?_)
  · set w : (τ × F × V) × (τ × F × V) → E × E := fun a =>
      S.G g (a.1.2.2 + a.2.2.2) + (a.1.2.1 + a.2.2.1) • R with hw
    have h2 := half (pairs Λ) w fun a ha => by
      rw [mem_pairs] at ha
      exact ⟨mem_pairs.2 ⟨ha.1.symm, ha.2.1.symm, ha.2.2.symm⟩, ha.2.2, by
        simp only [hw, Prod.fst_swap, Prod.snd_swap, add_comm]⟩
    refine le_trans (Set.ncard_le_ncard ?_) ((nc_union ((pairs Λ).image w)
      (fun t c => t ≠ 0 ∧ S.G' (γ c) t = 0) 1 fun t _ => ?_).trans (by omega))
    · rintro c ⟨e, x, v, x', v', a, b, h, h'⟩
      refine ⟨_, mem_image.2 ⟨((e, x, v), (e, x', v')), mem_pairs.2 ⟨⟨a, b⟩, rfl, fun q => h ?_⟩, rfl⟩, h, h'⟩
      obtain ⟨rfl, rfl⟩ : x = x' ∧ v = v' := by simpa using q
      rw [two F, two F]; simp
    · exact (Set.ncard_le_one (Set.toFinite _)).2 fun c hc c' hc' => hγ (S.hG' t hc.1 _ _ hc.2 hc'.2)
  · by_cases h : ∃ U, Slope (Λ : Set (τ × F × V)) U ∧ ¬ Valid ρ U.1.1 ∧ S.G g U = R
    · obtain ⟨U, a, b, c⟩ := h
      obtain ⟨k, hk⟩ := not_forall.1 b
      obtain ⟨T, t1, t2⟩ := sparse S.ex (fun k => ρ.c k (emb U.1.1)) k hk (fun _ e => S.hex e) (S.s - 1)
        fun k => Nat.le_sub_one_of_lt (S.hs k)
      refine le_trans (Set.ncard_le_ncard ?_) ((nc_union T (fun t c => al c = t) f
        fun t _ => hal t).trans (Nat.mul_le_mul_right _ t1))
      rintro c' ⟨U', a', -, c'', e⟩
      obtain rfl := slope_uniq h1 a a' (c.trans c''.symm)
      exact ⟨_, t2 _ e, rfl⟩
    · refine le_trans (le_of_eq ((Set.ncard_eq_zero (Set.toFinite _)).2
        (Set.eq_empty_of_forall_notMem ?_))) (Nat.zero_le _)
      exact fun c ⟨U, a, b, c, _⟩ => h ⟨U, a, b, c⟩

/-- two distinct elements passing P_e have distinct x and a slope with G = R -/
lemma pass_pair {Λ g R al γ} (h1 : ¬ S.badRound1 Λ g) (h2 : ¬ badRound2 ρ Λ g R al γ) {e x v x' v'}
    (a : (e, x, v) ∈ Λ) (b : (e, x', v') ∈ Λ)
    (p : S.G' γ (S.G g v + x • R) = S.G' γ (S.G g v' + x' • R)) :
    (x = x' → v = v') ∧ (x ≠ x' → S.G g ((x + x')⁻¹ • (v + v')) = R) := by
  have h : S.G g (v + v') + (x + x') • R = 0 := by
    by_contra c
    refine h2 (.inl ⟨e, x, v, x', v', a, b, c, ?_⟩)
    rw [map_add (S.G g), add_smul, add_add_add_comm, map_add, p, ← map_add, two F, map_zero]
  refine ⟨?_, fun c => ?_⟩
  · rintro rfl
    by_contra c
    exact h1 (.inr ⟨e, x, v, v', a, b, c, by simpa [two F] using h⟩)
  · rw [map_smul, (ne_add F).1 h, inv_smul_smul₀ fun q => c ((ne_add F).1 q)]

/-- **Round 3**: at most d of the |F|^τ points (Λ arbitrary) -/
theorem round3 [Finite F] (Key : V → Prop) (hK : ∀ U, Valid ρ U.1.1 → Key U) (Λ : Set (τ × F × V))
    (g R al γ P Ac) (h1 : ¬ S.badRound1 Λ g) (h2 : ¬ badRound2 ρ Λ g R al γ) :
    {x | badRound3 ρ Key Λ g R al γ P Ac x}.ncard ≤ S.d := by
  classical
  by_cases h : ∀ x ∈ {x | badRound3 ρ Key Λ g R al γ P Ac x}, ∀ y ∈ {x | badRound3 ρ Key Λ g R al γ P Ac x}, x = y
  · exact ((Set.ncard_le_one (Set.toFinite _)).2 h).trans (S.hJ _ S.hd).1
  push Not at h
  obtain ⟨x, ⟨⟨v, a, av⟩, nk⟩, y, ⟨⟨w, b, bw⟩, -⟩, hxy⟩ := h
  obtain ⟨e0, he⟩ := Function.ne_iff.1 hxy
  set U := (x e0 + y e0)⁻¹ • (v e0 + w e0)
  have sU : Slope Λ U := ⟨_, _, _, _, _, a e0, b e0, he, rfl⟩
  have gU : S.G g U = R := (pass_pair ρ h1 h2 (a e0) (b e0) ((av.1 _).trans (bw.1 _).symm)).2 he
  have cU : Cs ρ al U.1.1 ≠ 0 := fun c => h2 (.inr ⟨U, sU, fun q => nk ⟨U, sU, hK U q⟩, gU, c⟩)
  set r : τ → V := fun e => v e + x e • U with hr
  obtain ⟨T, t1, t2⟩ := sparse (ι := Option S.J) (fun o => o.elim S.d fun j => S.d - j.1)
    (fun o => o.elim (Cs ρ al U.1.1) fun j => A ρ al (S.mB r) (S.mM r) U.1.1 U.1.2 j - Ac j) none cU
    (by rintro (_ | ⟨j, hj⟩) e
        · rfl
        · have := S.hJ j hj; simp at e; omega) S.d (by rintro (_ | _) <;> simp)
  refine le_trans (Set.ncard_le_ncard_of_injOn (t := ↑T) S.Dx ?_ S.Dx_inj.injOn) (by simpa using t1)
  rintro x' ⟨⟨v', a', av'⟩, -⟩
  have : v' = fun e => r e + x' e • U := funext fun e => by
    have q := pass_pair ρ h1 h2 (a e) (a' e) ((av.1 _).trans (av'.1 _).symm)
    by_cases c : x e = x' e
    · simp only [hr]; rw [← c, add_assoc, two F, add_zero, q.1 c]
    · have := slope_uniq h1 sU ⟨_, _, _, _, _, a e, a' e, c, rfl⟩ (gU.trans (q.2 c).symm)
      simp only [hr]
      rw [add_assoc, ← add_smul, this, smul_inv_smul₀ fun q => c ((ne_add F).1 q), ← add_assoc, two F,
        zero_add]
  have z := av'.2
  rw [this, Z_merge] at z
  refine t2 _ ?_
  rw [← sub_eq_zero, add_sub_assoc, ← sum_sub_distrib, ← sum_coe_sort] at z
  rw [Fintype.sum_option, ← z]
  simp only [Option.elim]
  congr 1
  · ring
  · exact sum_congr rfl fun _ _ => by ring
#print axioms A_unique
#print axioms round1
#print axioms round2
#print axioms round3
end Par
end Line
