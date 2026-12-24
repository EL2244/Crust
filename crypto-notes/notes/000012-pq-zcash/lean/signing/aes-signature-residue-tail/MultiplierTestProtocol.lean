import StateRestoration
import SubspaceCounting
/-! The protocol with the multiplier test in round 1, for lists of columns: a place may
hold several versions, and the prover picks the version after J. -/
open Finset Polynomial
namespace AesProofSig
open MultiplierTest AesBytes
variable {S L P ι X Y Cj Vn : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L]
  [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Cj]
  {n κ a m q : ℕ} (pb : Pub S L P ι X Y n κ a m q)

namespace Pub
/-- The middle rounds, from tau on, as in proto, before any last round fn. -/
noncomputable def mid (fn : (Fin n ⊕ Y → L) → (Fin κ → L) → L → Proto) (τ : (Fin m → L) × (Fin a → L)) : Proto :=
  qt pb.hp pb.A pb.B pb.C pb.ζq fun A B C s pw =>
  zc (os (eqv τ.2) pb.pa pb.Pi fun F y G ε =>
    desc (joint (desc (fun c y => cs κ fn (fun w j => c (w, j) 0) y) pb.n2 ((pb.φ ^ 2 ^ pb.n1) ^ 2))
      (pb.φ ^ 2 ^ pb.n1) (Sum.elim (fun t => (G t).1) fun x => (pb.Lin x).1)
      (Sum.elim (fun t => ε t - (G t).2) fun x => - (pb.Lin x).2)) pb.n1 pb.φ F.1 (y - F.2)) m τ.1 A B C pb.ζ s pw
example {η} (J : Cj → Finset P) (good D col mask E) : pb.proto (η := η) J good D col mask E =
    .round Unit _ fun _ g => .round {R : Fin η → S[X] // ∀ i, (R i).natDegree ≤ pb.d} _ fun R τ =>
      pb.mid (pb.fin J good col (pass pb.x D col mask g R.1) (E g R.1)) τ := rfl
def midErrs (eJ : ℚ) : List ℚ := ((2 * q : ℕ):ℚ) / Fintype.card L :: (List.replicate m ((2:ℚ) / Fintype.card L) ++
  ((1:ℚ) / Fintype.card L :: 0 :: pb.backErrs eJ))
variable {eJ : ℚ} {fn : (Fin n ⊕ Y → L) → (Fin κ → L) → L → Proto}
lemma mid_keep (h : ∀ a' ρ y, Doomed (fn a' ρ y) [eJ]) (τ) : Doomed (pb.mid fn τ) (pb.midErrs eJ) :=
  Doomed.keep (by positivity) fun _ _ => zc_keep _ _ _ (by positivity) (fun _ _ _ _ _ =>
    Doomed.keep (by positivity) fun _ _ => Doomed.keep le_rfl fun _ _ =>
      desc_sound 0 False _ _ 0 _ _ _ _ (fun _ _ _ => Doomed.keep (by positivity) fun _ _ =>
        desc_sound 0 False _ _ 0 _ _ _ _ (fun _ _ _ => cs_keep _ _ (by positivity) _ _ _ _ h) (by simp)) (by simp))
    _ _ _ _ _ _ _ _
theorem mid_sound (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1) (F : Fin n → S[X]) (rel : ¬ pb.Rel F)
    (hf : ∀ a' ρ y, ∑ w, a' w * ∑ j, eqv ρ j * pb.sym F (w, j) ≠ y → Doomed (fn a' ρ y) [eJ]) :
    pr (fun τ => ¬ Doomed (pb.mid fn τ) (pb.midErrs eJ)) ≤ ((a + m : ℕ):ℚ) / Fintype.card L := by
  have back : ∀ (f : Form L _) y (G : Cube a → Form L _) (ε : Cube a → L),
      ¬ ((pb.ev F f = y ∧ ∀ t, pb.ew F (G t) = ε t) ∧ ∀ x, pb.ew F (pb.Lin x) = 0) →
      Doomed (desc (joint (desc (fun c y => cs κ fn (fun w j => c (w, j) 0) y) pb.n2 ((pb.φ ^ 2 ^ pb.n1) ^ 2))
        (pb.φ ^ 2 ^ pb.n1) (Sum.elim (fun t => (G t).1) fun x => (pb.Lin x).1)
        (Sum.elim (fun t => ε t - (G t).2) fun x => - (pb.Lin x).2)) pb.n1 pb.φ f.1 (y - f.2)) (pb.backErrs eJ) := by
    intro f y G ε h
    refine desc_sound (pb.sym F) _ _ _ (pb.n2 + 1) _ _ _ _ (joint_sound (pb.sym F) _ _ pb.n2 _ _ _ fun c y h => ?_) ?_
    · refine desc_sound (pb.sym F) True _ _ 0 _ _ _ _ (fun c y h => ?_) (by simpa using h)
      exact cs_sound _ κ _ _ (fun w j => pb.sym F (w, j)) _ hf (by simpa [lin_zero] using h)
    · rintro ⟨h1, h2⟩
      exact h ⟨⟨(pb.ev_iff _ _ _).2 h1, fun t => (pb.ew_iff _ _ _).2 (h2 (.inl t))⟩,
        fun x => (pb.ew_iff _ _ _).2 (by simpa using h2 (.inr x))⟩
  by_cases hl : ∀ x, pb.ew F (pb.Lin x) = 0
  swap
  · rw [pr_false fun τ h => h (Doomed.keep (by positivity) fun _ _ => zc_keep _ _ _ (by positivity) (fun _ _ _ _ _ =>
      Doomed.keep (by positivity) fun _ _ => Doomed.keep le_rfl fun _ _ => back _ _ _ _ fun z => hl z.2) _ _ _ _ _ _ _ _)]
    positivity
  obtain ⟨t, b, h, hb⟩ : ∃ t b h, pb.ew F (pb.A t b h) * pb.ev F (pb.B t b h) ≠ pb.ev F (pb.C t b h) := by
    by_contra z; push Not at z; exact rel ⟨z, hl⟩
  refine (pr_mono fun τ hτ => ?_).trans (pr_tau a m
    (fun t b => pb.ew F (pb.A t b h) * pb.ev F (pb.B t b h) - pb.ev F (pb.C t b h))
    fun z => hb (sub_eq_zero.1 (congrFun (congrFun z t) b)))
  by_contra z
  refine hτ (qt_sound (pb.ev F) (pb.ew F) pb.hp hh hq (eqv τ.2) τ.1 _ _ _ _ _ _ h z fun A B C s pw h1 => ?_)
  exact zc_sound (pb.ev F) (pb.ew F) (eqv τ.2) _ _ (os_sound (pb.ev F) (pb.ew F) _ _ _ _ _ fun f y G ε h2 =>
    back f y G ε fun z => h2 z.1) m _ _ _ _ _ _ _ h1

variable (J : Cj → Finset P) (good : Cj → Prop) (d r : ℕ) (Bm : Fin (r + 1) → S[X])
  (Dom : Finset Vn) (pl : Vn → P) (col : Vn → Fin n → S) (cb : Vn → L)
/-- Last round: V has degree at most d (pb.d is only the width of the reading cf, d + r in the protocol);
each queried place has SOME passing version that matches V. -/
def finM (Us : Finset Vn) (E : Prop) (a' : Fin n ⊕ Y → L) (ρ : Fin κ → L) (y : L) : Proto :=
  .round {V : L[X] // V.natDegree ≤ d ∧
      ∑ j, eqv ρ j * pb.rd V j = y - ∑ r, a' (.inr r) * ∑ j, eqv ρ j * pb.pubv r j} Cj
    fun V c => .done (good c ∧ (∀ p ∈ J c, ∃ u ∈ Us, pl u = p ∧
      V.1.eval (algebraMap S L (pb.x p)) = ∑ w, a' (.inl w) * algebraMap S L (col u w)) ∧ E)
open Classical in
noncomputable def passM (f : Fin (r + 1) → L × L) (R : L[X]) : Finset Vn :=
  Dom.filter (Passes (fun u => pb.x (pl u)) col cb r Bm (fun k => (r + 1) * k.1.val + k.2.val) f R)
noncomputable def protoM (E : (Fin (r + 1) → L × L) → L[X] → Prop) : Proto :=
  .round Unit (Fin (r + 1) → L × L) fun _ f =>
  .round {R : L[X] // R.natDegree ≤ d + r} ((Fin m → L) × (Fin a → L)) fun R τ =>
  pb.mid (pb.finM J good d pl col (pb.passM r Bm Dom pl col cb f R.1) (E f R.1)) τ
/-- Extraction succeeds on U: there are s = d + 2 + 2r versions at distinct places, every such choice fits fractions G/D,
and for every fit the polynomial parts satisfy the relation. -/
def Ext (U : Finset Vn) : Prop :=
  (∃ T ⊆ U, Set.InjOn pl T ∧ T.card = d + 2 + 2 * r) ∧
  ∀ T ⊆ U, Set.InjOn pl T → T.card = d + 2 + 2 * r → Flat (fun u => pb.x (pl u)) col d r T ∧
    ∀ D G, Fits (fun u => pb.x (pl u)) col d r T D G → pb.Rel fun i => G i / D

theorem rbrM (v : ℕ) (hJ : ∀ A : Finset P, A.card ≤ d + 1 + 2 * r → pr (fun c => good c ∧ J c ⊆ A) ≤ eJ)
    (hx : Function.Injective pb.x) (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1)
    (hm : ∀ j, (Bm j).Monic) (hd : ∀ j, (Bm j).natDegree = j) (hv : ∀ p, (Dom.filter (pl · = p)).card ≤ v)
    (E) (hE : ∀ f R, E f R → ¬ pb.Ext d r pl col (pb.passM r Bm Dom pl col cb f R)) :
    Doomed (pb.protoM J good d r Bm Dom pl col cb E)
      ((v : ℚ) ^ (d + 2 + 2 * r) * (Fintype.card P).choose (d + 2 + 2 * r) * (((r + 1) * n : ℕ) / Fintype.card L) ^ (r + 1) ::
        ((a + m : ℕ):ℚ) / Fintype.card L :: pb.midErrs eJ) := by
  classical
  set ξ := fun u => pb.x (pl u)
  have ij : ∀ T : Finset Vn, Set.InjOn ξ T ↔ Set.InjOn pl T := fun T =>
    ⟨fun h _ a _ b e => h a b (congrArg pb.x e), fun h _ a _ b e => h a b (hx e)⟩
  have im : ∀ T : Finset Vn, (T.image ξ).card = (T.image pl).card := fun T => by
    rw [← card_image_of_injective _ hx, image_image]; rfl
  have M := multiplier_test_rows (L := L) n d r v (Fintype.card P) ξ col cb Bm hm hd Dom (fun y => by
    by_cases h : ∃ p, pb.x p = y
    · obtain ⟨p, rfl⟩ := h
      refine le_trans (card_le_card fun u hu => ?_) (hv p)
      simp only [mem_filter] at hu ⊢; exact ⟨hu.1, hx hu.2⟩
    · rw [filter_eq_empty_iff.2 fun u _ e => h ⟨_, e⟩]; simp) (by convert (im Dom).le.trans (card_le_univ _))
  refine Doomed.round (fun _ f => ∃ R : L[X], R.natDegree ≤ d + r ∧ ∃ A ⊆ Dom, Set.InjOn ξ A ∧ d + 2 + 2 * r ≤ A.card ∧
    (∀ p ∈ A, Passes ξ col cb r Bm (fun k => (r + 1) * k.1.val + k.2.val) f R p) ∧ ¬ Flat ξ col d r A)
    (fun _ => (pr_le_of_card fun T hT => (card_le_card fun f hf => by
      simp only [mem_filter, mem_univ, true_and]; exact hT f hf).trans M).trans (le_of_eq ?_)) fun _ f hf R => ?_
  · have : (Fintype.card L : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    push_cast; rw [div_pow, mul_pow _ (Fintype.card L : ℚ), mul_pow (Fintype.card L : ℚ)]; field_simp
  set U := pb.passM r Bm Dom pl col cb f R.1 with hUd
  have hU : ∀ A ⊆ U, Set.InjOn ξ A → d + 2 + 2 * r ≤ A.card → Flat ξ col d r A := fun A hA hi hc => by_contra fun h =>
    hf ⟨R.1, R.2, A, fun u hu => (mem_filter.1 (hA hu)).1, hi, hc, fun u hu => (mem_filter.1 (hA hu)).2, h⟩
  by_cases few : (U.image pl).card ≤ d + 1 + 2 * r
  · refine (pr_false fun τ h => h (pb.mid_keep (fun _ _ _ => ?_) τ)).le.trans (by positivity)
    refine Doomed.round (fun _ c => good c ∧ J c ⊆ U.image pl) (fun _ => hJ _ few) fun _ _ h w => h ⟨w.1, fun p hp => ?_⟩
    obtain ⟨u, a, b, _⟩ := w.2.1 p hp
    exact mem_image.2 ⟨u, a, b⟩
  by_cases ok : pb.Ext d r pl col U
  · refine (pr_false fun τ h => h (pb.mid_keep (fun _ _ _ => ?_) τ)).le.trans (by positivity)
    exact Doomed.keep ((pr_nonneg _).trans (hJ ∅ (by simp))) fun _ _ w => hE _ _ w.2.2 ok
  have hne : U.Nonempty := image_nonempty.1 (card_pos.1 (show 0 < (U.image pl).card by omega))
  have sub : ∀ T ⊆ U, Set.InjOn ξ T → ∃ A T' D G, T ⊆ A ∧ Fits ξ col d r A D G ∧ T' ⊆ U ∧ Set.InjOn ξ (T' : Finset Vn) ∧
      T'.card = d + 2 + 2 * r ∧ Fits ξ col d r T' D G := by
    intro T hT hi
    obtain ⟨A, h1, h2, h3, h4⟩ := extend ξ U T hne hT hi
    have h5 : A.card = (U.image pl).card := by rw [h4]; convert im U
    obtain ⟨D, G, hf⟩ := hU A h2 h3 (by omega)
    obtain ⟨T', hS, hc⟩ := exists_subset_card_eq (s := A) (n := d + 2 + 2 * r) (by omega)
    exact ⟨A, T', D, G, h1, hf, hS.trans h2, h3.mono hS, hc, hf.1, hf.2.1, hf.2.2.1, fun p hp => hf.2.2.2 p (hS hp)⟩
  obtain ⟨T0, a1, a2, a3, D0, G0, a4, rel⟩ : ∃ T ⊆ U, Set.InjOn pl T ∧ T.card = d + 2 + 2 * r ∧
      ∃ D G, Fits ξ col d r T D G ∧ ¬ pb.Rel fun i => G i / D := by
    by_contra z
    obtain ⟨_, T', D, G, _, _, b1, b2, b3, b4⟩ := sub ∅ (empty_subset _) (by simp)
    exact ok ⟨⟨T', b1, (ij _).1 b2, b3⟩, fun T h1 h2 h3 => ⟨hU T h1 ((ij _).2 h2) h3.ge,
      fun D G h4 => by_contra fun h5 => z ⟨T, h1, h2, h3, D, G, h4, h5⟩⟩⟩
  refine pb.mid_sound hh hq _ rel fun a' ρ y h => ?_
  refine Doomed.round (fun V c => good c ∧ J c ⊆ (U.filter fun u =>
    V.1.eval (algebraMap S L (ξ u)) = ∑ w, a' (.inl w) * algebraMap S L (col u w)).image pl) (fun V => hJ _ ?_)
    fun V c hc w => hc ⟨w.1, fun p hp => ?_⟩
  · by_contra big
    set W := U.filter fun u => V.1.eval (algebraMap S L (ξ u)) = ∑ w, a' (.inl w) * algebraMap S L (col u w)
    obtain ⟨T, _, t1, t2, t3⟩ := extend ξ W ∅ (image_nonempty.1 (card_pos.1 (show 0 < (W.image pl).card by omega)))
      (empty_subset _) (by simp)
    have t4 : T.card = (W.image pl).card := by rw [t3]; convert im W
    obtain ⟨A, T', D, G, b0, bf, b1, b2, b3, b4⟩ := sub T (t1.trans (filter_subset _ _)) t2
    have e : V.1 = trueV (fun i => G0 i / D0) fun w => a' (.inl w) := by
      refine (j_step ξ col d r A T D G bf b0 t2 (by omega) _ V.1 V.2.1 fun u hu => (mem_filter.1 (t1 hu)).2).trans
        (sum_congr rfl fun i _ => ?_)
      rw [part_eq D D0 (G i) (G0 i) b4.1 a4.1 (list_unique ξ col d r U (fun S hS h1 h2 => hU S hS h1 h2.ge) T0 a1
        ((ij _).2 a2) a3 D0 G0 a4 i _ T' rfl b1 b2 b3 D G b4)]
    have := V.2.2
    rw [e, trueV_claim] at this
    exact h (by linear_combination this)
  · obtain ⟨u, a, rfl, b⟩ := w.2.1 p hp
    exact mem_image.2 ⟨u, mem_filter.2 ⟨a, b⟩, rfl⟩

/-- Perfect completeness of the same verifier. -/
theorem completeM (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1) (hd : ∀ j, (Bm j).natDegree ≤ r)
    (F : Fin n → S[X]) (hF : ∀ w, (F w).natDegree ≤ d) (Λ : L[X]) (hΛ : Λ.natDegree ≤ d + r) (rel : pb.Rel F) :
    Complete (pb.protoM J (fun _ => True) d r Bm univ id (fun p w => (F w).eval (pb.x p))
      (fun p => Λ.eval (algebraMap S L (pb.x p))) fun _ _ => True) := by
  refine ⟨(), fun f => ?_⟩
  obtain ⟨R, hR, hp⟩ := MultiplierTest.complete pb.x d r Bm hd (fun k : Fin n × Fin (r + 1) => (r + 1) * k.1.val + k.2.val) f F hF Λ hΛ
  refine ⟨⟨R, hR⟩, fun τ => ?_⟩
  refine qt_complete (pb.ev F) (pb.ew F) pb.hp hh hq (eqv τ.2) τ.1 _ _ _ _ _ (fun h => by simp [val, rel.1])
    fun A B C s pw h1 => zc_complete (pb.ev F) (pb.ew F) (eqv τ.2) _
      (os_complete (pb.ev F) (pb.ew F) _ _ _ _ fun f y G ε h2 => ?_) m _ _ _ _ _ _ _ h1
  refine desc_complete (pb.sym F) _ (pb.n2 + 1) _ _ _ _ (fun c y h => joint_complete (pb.sym F) _ pb.n2 _ _ _
    (fun c y h => ?_) c y h ?_) ((pb.ev_iff _ _ _).1 h2.1)
  · refine desc_complete (pb.sym F) _ 0 _ _ _ _ (fun c y h => ?_) (by simpa using h)
    refine cs_complete κ _ _ (fun w j => pb.sym F (w, j)) _ (fun a' ρ y h => ?_) (by simpa [lin_zero] using h)
    exact ⟨⟨trueV F fun w => a' (.inl w), natDegree_sum_le_of_forall_le _ _ fun w _ =>
      (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hF w)), by rw [trueV_claim, h]⟩,
      fun c => ⟨trivial, fun p _ => ⟨p, (@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, hp p⟩, rfl, trueV_eval _ _ _⟩, trivial⟩⟩
  · rintro (t | x)
    · exact (pb.ew_iff _ _ _).1 (h2.2 t)
    · simpa using (pb.ew_iff _ _ _).1 (rel.2 x)
end Pub

/-- The shown-key instance at k = 16 (12 rows), the four sets with the multiplier test; at most 2^sh versions a place
(a hypothesis on the list). The prover wins if the verifier
accepts and there are no s versions, or some s versions fit no fractions, or some fit reads a key that is no preimage. -/
theorem ls_aes_M (N l hb g1 g r sh : ℕ) (e : Fin N ↪ Fin (2 ^ hb))
    (set : (N, l, hb, g1, g, r, sh) ∈ [(3584, 17, 12, 0, 8, 3, 0), (1024, 24, 10, 0, 10, 3, 0),
      (3584, 18, 12, 0, 6, 6, 7), (1024, 25, 10, 2, 10, 5, 6)])
    (pb : Pub K LL (Fin N) (Fin 4) Unit Y 12 4 2 5 3) (ly q) (hc : Compiles pb ly q) (h1 : pb.n1 = 2) (h2 : pb.n2 = 3)
    (hx : Function.Injective pb.x) (hh : Function.Injective pb.hp) (extra : (Fin l → Fin (2 ^ hb)) → Prop)
    (Bm : Fin (r + 1) → K[X]) (hm : ∀ j, (Bm j).Monic) (hd : ∀ j, (Bm j).natDegree = j)
    (Dom : Finset Vn) (pl : Vn → Fin N) (col : Vn → Fin 12 → K) (cb : Vn → LL)
    (hv : ∀ p, (Dom.filter (pl · = p)).card ≤ 2 ^ sh) :
    Doomed ((pb.protoM (fun c : Fin l → Fin (2 ^ hb) => univ.filter fun p => ∃ i, e p = c i)
      (fun c => Function.Injective c ∧ (∀ i, ∃ p, e p = c i) ∧ extra c) (15 + l) r Bm Dom pl col cb fun f R =>
        ¬ ((∃ T ⊆ pb.passM r Bm Dom pl col cb f R, Set.InjOn pl T ∧ T.card = 15 + l + 2 + 2 * r) ∧
          ∀ T ⊆ pb.passM r Bm Dom pl col cb f R, Set.InjOn pl T → T.card = 15 + l + 2 + 2 * r →
            Flat (fun u => pb.x (pl u)) col (15 + l) r T ∧ ∀ D G, Fits (fun u => pb.x (pl u)) col (15 + l) r T D G →
              ∀ i < 32, pk (key q (ly.wire pb.d fun w => G w / D)) i = q i)).gr
      [g1, 3, 3, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, g]) (List.replicate 21 (1 / 2 ^ 128)) := by
  refine Doomed.mono _ _ _ ?_ (Doomed.gr _ _ _ ?_ (pb.rbrM _ _ (15 + l) r Bm Dom pl col cb (2 ^ sh)
    (eJ := ((15 + l + 1 + 2 * r).descFactorial l : ℚ) / (Fintype.card (Fin (2 ^ hb)) : ℚ) ^ l)
    (fun A hA => (pr_mono fun c h => ⟨h.1.1, fun i => ?_⟩).trans (pr_tuple l _ (A.map e) (by simpa using hA)))
    hx hh (by simp) hm hd hv _ fun f R hE ex => hE ⟨ex.1, fun T a b c => ⟨(ex.2 T a b c).1, fun D G fit i hi => ?_⟩⟩))
  · simp only [Pub.midErrs, Pub.backErrs, h1, h2, card_L, Fintype.card_fin]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at set
    rcases set with s | s | s | s <;> obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := s <;>
      rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
  · simp [Pub.midErrs, Pub.backErrs, h1, h2]
  · have := sat_key q _ ((rel_iff hc _).1 ((ex.2 T a b c).2 D G fit))
    unfold pk
    split_ifs with c
    · exact (this i c).1
    · rw [(this (i - 16) (by omega)).2, show 16 + (i - 16) = i by omega]
  · obtain ⟨p, hp⟩ := h.1.2.1 i
    exact mem_map.2 ⟨p, h.2 (mem_filter.2 ⟨mem_univ _, i, hp⟩), hp⟩
end AesProofSig
#print axioms AesProofSig.Pub.completeM
#print axioms AesProofSig.ls_aes_M
#print axioms AesProofSig.Pub.rbrM
