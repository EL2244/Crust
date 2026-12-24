import Vrf.Ring.Proof.HashedProper
import Vrf.Ring.Proof.HashedCalls
import Vrf.Ring.Proof.Headline
/-! # The bounds of the Ascon ring VRF for the code's hashes -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ascon Vrf.Vole Vrf.Ideal Vrf.Nizk Vrf.Nizk.Digests
theorem findSome_cons_congr {α β} {f : α → Option β} {x} {l l' : List α} (h : l.findSome? f = l'.findSome? f) :
    (x :: l).findSome? f = (x :: l').findSome? f := by rw [List.findSome?_cons, List.findSome?_cons, h]
namespace Setup
variable (S : Setup) (ℓ : S.Lanes) (X M : Type)
def owns (s : S.St X M) (τ : (S.digests ℓ X M).Mark) : Prop := ∀ s' r, S.mark X M τ = .salt s' r → s' = s
theorem quiet {o : S.Point X M → Bool} (h : ∀ z, o z → ∃ τ, S.mark X M τ = z) : (S.whole X M).ops.Quiet o :=
  (S.whole X M).quiet rfl fun z x => by obtain ⟨⟨_ | _, _⟩, rfl⟩ := h z x <;> rfl
theorem quiet_foreign (s) : (S.whole X M).ops.Quiet (foreign (S.owns ℓ X M s)) :=
  S.quiet X M fun _ x => have ⟨τ, e, _⟩ := of_decide_eq_true x; ⟨τ, e⟩
theorem quiet_marked : (S.whole X M).ops.Quiet (S.digests ℓ X M).marked := S.quiet X M fun z x => by
  induction z using (S.digests ℓ X M).ι.cases with
  | h τ => exact ⟨τ, rfl⟩
  | h' y => rw [marked_rest] at x; cases x
theorem salt_own (s r) : ((S.whole X M).ops.salt s r).Calls (foreign (S.owns ℓ X M s)) 0 :=
  .call_zero (o := foreign (S.owns ℓ X M s)) (decide_eq_false fun ⟨_, e, n⟩ => n fun _ _ x => by cases (e.symm.trans x); rfl) 0
theorem first_own (s σ f m) : ((S.whole X M).ops.C.first s σ f m).Calls (foreign (S.owns ℓ X M s)) 0 :=
  .call_zero (o := foreign (S.owns ℓ X M s)) (decide_eq_false fun ⟨_, e, n⟩ => n fun _ _ x => by cases (e.symm.trans x)) 0
theorem seed_mine (s) (L : Log (Pt.Ans : S.Point X M → Type)) :
    (S.whole X M).faker.seed (mine (S.owns ℓ X M s) L) = (S.whole X M).faker.seed L := by
  funext σ i j c
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [mine, List.filter_cons]
    split
    · exact findSome_cons_congr ih
    · rename_i h
      obtain ⟨z, v⟩ := x
      simp only [decide_eq_true_eq, not_forall] at h
      obtain ⟨⟨_ | _, _⟩, rfl, -⟩ := h <;> exact ih
theorem lookup_mine {Z : Type} {V : Z → Type} {δ : Digests V} (own : δ.Mark → Prop) (L : Log V) {z} (h : foreign own z = false) :
    (mine own L).dlookup z = L.dlookup z := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨y, v⟩ := x
    rw [mine, List.filter_cons]
    by_cases e : z = y
    · subst e
      rw [if_pos (decide_eq_true fun τ e => by_contra fun n => of_decide_eq_false h ⟨τ, e, n⟩)]; simp
    · rw [List.dlookup_cons_ne _ ⟨y, v⟩ e]
      split
      · rw [List.dlookup_cons_ne _ ⟨y, v⟩ e]; exact ih
      · exact ih
theorem isLocal (p : Stm (Fin S.N → Block) X M Block → Block × Block) (hp : ∀ g g' x m m' v v', p ⟨g, x, m, v⟩ = p ⟨g', x, m', v'⟩) :
    (S.system X M).Local (S.digests ℓ X M) (S.owns ℓ X M) (fun s s' => s.1 = s'.1) (fun s => s.2 = p s.1) 2 where
  unset u τ := List.findSome?_eq_none_iff.2 fun y _ => by
    rcases y with ⟨_, _ | m⟩
    · rfl
    · rcases τ with ⟨_ | _, _⟩ <;> rfl
  unguessed u τ v := by
    refine (congrArg _ (List.flatMap_eq_nil_iff.2 fun y _ => ?_)).trans List.take_nil
    rcases y with ⟨_, _ | m⟩
    · rfl
    · rcases τ with ⟨_ | _, _⟩ <;> rfl
  same s s' h h' := ⟨fun e => .inl (Prod.ext e (by rw [h, h', e])), fun e => congrArg Prod.fst (e.elim id And.left)⟩
  prove s w := ⟨Prog.Calls.law (.sample_bind fun _ => (S.quiet_foreign ℓ X M s).prove (S.salt_own ℓ X M s) (S.first_own ℓ X M s) _ _),
    Prog.Calls.law (.sample_bind fun _ => (S.quiet_marked ℓ X M).prove (fun _ => .call_one _) (fun _ _ _ => .call_one _) _ _)⟩
  verify s π := ⟨Prog.Calls.law (.ite ((S.quiet_foreign ℓ X M s).verify (S.salt_own ℓ X M s) (S.first_own ℓ X M s) _) trivial),
    Prog.Calls.law (.ite ((S.quiet_marked ℓ X M).verify (fun _ => .call_one _) (fun _ _ _ => .call_one _) _) trivial)⟩
  simulate s u := by
    constructor <;> refine Prog.Calls.law ?_ <;> simp only [system, Whole.system, Ops.system] <;> split
    · trivial
    · exact .sample_bind fun _ => ((S.quiet_foreign ℓ X M s).fake (S.salt_own ℓ X M s) (S.first_own ℓ X M s) _
        (S.quiet_foreign ℓ X M s).labels _).bind (b := 0) fun _ => trivial
    · trivial
    · exact .sample_bind fun _ => ((S.quiet_marked ℓ X M).fake (fun _ => .call_one _) (fun _ _ _ => .call_one _) _
        (S.quiet_marked ℓ X M).labels _).bind (b := 0) fun _ => trivial
  extract s L L' π e := by
    simp only [system, Whole.system, Ops.system]
    exact congrArg (List.find? _ <| List.filterMap _ ·) ((S.quiet_foreign ℓ X M s).candidates (S.salt_own ℓ X M s) (S.first_own ℓ X M s) _
      (fun z h => by rw [← lookup_mine _ L h, e, lookup_mine _ L' h]) (by rw [← S.seed_mine ℓ X M s L, e, seed_mine]) π)
  inj := by
    rintro (⟨x, m, v, r⟩ | b) q q' ⟨s, g, o⟩ ⟨s', g', o'⟩ e
    · obtain rfl := o _ _ rfl
      obtain rfl := o' _ _ rfl
      exact Prod.ext (Sum.inl.inj (congrFun e ⟨0, Nat.one_pos⟩)) (g.trans ((hp ..).trans g'.symm))
    · exact ℓ.inj _ _ fun j => congrArg (·.2.2) (Sum.inr.inj (congrFun e j))
instance : Fintype (S.digests ℓ X M).A := have := ℓ.fin; inferInstanceAs (Fintype ((Fin S.N → Block) ⊕ Fin 8 × S.z.Salt × ℓ.L))
def pos : (S.digests ℓ X M).A → ℕ | .inl _ => 0 | .inr x => x.1
theorem pos_parts (b p j) : S.pos ℓ X M ((S.digests ℓ X M).parts b p j) = j.val := by
  rcases b with _ | _
  exacts [(Nat.lt_one_iff.1 j.2).symm, rfl]
theorem k_le (b) : (S.digests ℓ X M).k b ≤ 8 := by rcases b with _ | _ <;> simp [digests]
theorem law_mark (τ) : (Pt.law ((S.digests ℓ X M).ι.e τ)).map ((S.digests ℓ X M).ι.m τ) = unif _ := by
  rcases τ with ⟨_ | _, _⟩ <;> exact PMF.map_id _
theorem clash_le (h : S.Small) (q n : ℕ) {N : ℝ} (hN : q + n * S.nv X M ≤ N) :
    ((q : ℝ) + (8 : ℕ) * ((2 : ℕ) * n)) ^ 2 / Fintype.card (S.digests ℓ X M).D ≤ N ^ 2 / 2 ^ 256 := by
  have : (16 : ℝ) ≤ S.nv X M := by exact_mod_cast Nat.le_add_left ..
  rw [show Fintype.card (S.digests ℓ X M).D = 2 ^ 256 from h.digest, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  gcongr
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
end Setup

theorem codedExtracts_of (H : AsconExtracts) : CodedExtracts := fun S ℓ X M α _ W₀ h => by
  intro C T q n m p f N
  refine C.simExt_proper (by unfold extErr; positivity) fun ω => ?_
  refine (simExt_le (S.isLocal ℓ X M (fun s => (C.inst s).val ω) fun _ _ _ _ _ _ _ => rfl) _ (S.law_mark ℓ X M) _ (S.pos_parts ℓ X M)
    (S.k_le ℓ X M) (H S X M h) (C.fits_settleTry ω f) (calls_of_le (fun c => by
      cases c <;> first | exact id | exact fun h => have := of_decide_eq_true h; @decide_eq_true _ (propDecidable _) this) (p ω))).trans ?_
  have := S.clash_le ℓ X M h q (n + m) le_rfl
  push_cast at this ⊢
  exact add_le_add le_rfl this
theorem codedExtracts : CodedExtracts := codedExtracts_of asconExtracts
theorem codedHides_of (H : AsconHides) : CodedHides := fun S ℓ X M _ W₀ h => by
  intro C
  refine ⟨lawful (S.isLocal ℓ X M (fun _ => default) fun _ _ _ _ _ _ _ => rfl) (S.k_le ℓ X M) (H S X M h).1 fun _ => rfl,
    fun B q n p f hn => C.slack_proper (by unfold zkErr Faker.stuck; positivity) fun ω => ?_⟩
  refine (slack_le (S.isLocal ℓ X M (fun s => (C.inst s).val ω) fun _ _ _ _ _ _ _ => rfl) _ (S.law_mark ℓ X M) _ (S.pos_parts ℓ X M)
    (S.k_le ℓ X M) (H S X M h).2 (C.fits_settleAsk ω f) (calls_of_le (fun c => by
      cases c <;> first | exact id | exact fun h => have := of_decide_eq_true h; @decide_eq_true _ (propDecidable _) this) (p ω))).trans ?_
  have := S.clash_le ℓ X M h q n (N := q + 2 * n * S.nv X M) (by nlinarith [show (0 : ℝ) ≤ n * S.nv X M by positivity])
  simp only [if_pos hn, zkErr, mul_div_assoc] at this ⊢
  linarith

theorem codedAnyKey : CodedAnyKey := fun S ℓ X M Y B _ _ _ W₀ h β A o a hh q s n c fit => by
  intro R N ε
  have e : R.Γ.simExt R.env (R.extR β A) ≤ ε := by
    simpa using codedExtracts S ℓ X M _ W₀ h _ hh 0 n ((reductionsProper _ _ _ _ _ _ _ R).1 β A) (R.extR_fits β fit)
  have z : stray R.T (R.strayR β A) = 0 := tableExact _ _ _ _
  refine ⟨?_, fun L => ⟨?_, fun Φ => ?_⟩⟩
  · linarith [few _ _ _ _ _ _ _ R β A]
  · linarith [unique _ _ _ _ _ _ _ R β L A]
  · linarith [(unbiased _ _ _ _ _ _ _ R β L Φ A).1]
open Scheme in
theorem codedHonest_of (H : AsconHides) : CodedHonest := fun S ℓ X M _ W₀ h U o a hh v n hn => by
  intro R nv stuck
  obtain ⟨law, hide⟩ := codedHides_of H S ℓ X M W₀ h
  have u : (U : ℝ) * Fintype.card KeyBits / Fintype.card Block = U / 2 ^ 160 := by
    rw [mapsFit.1, mapsFit.2.1, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ) ^ 320 = 2 ^ 160 * 2 ^ 160 by rw [← pow_add], mul_div_mul_right _ _ (by positivity)]
  refine ⟨fun A fit => ?_, fun Y _ _ A q hY fit => ?_⟩
  · intro N
    have p := ((reductionsProper _ _ _ _ _ Unit Unit R).2 U).1
    have h1 := hide _ _ _ (p A) (zkR_fits fit) hn
    have h2 := hide _ _ _ (p _) (zkR_fits (flip_fits fit)) hn
    have := secret _ _ X M _ R U A
    have := le_max_left (prf R.F (R.prfR A)) (prf R.F (R.prfR (R.flip A)))
    have := le_max_right (prf R.F (R.prfR A)) (prf R.F (R.prfR (R.flip A)))
    rw [abs_sub_le_iff]; constructor <;> linarith [‹_ ∧ _›.1, ‹_ ∧ _›.2]
  · intro N N'
    have b : A.Fits (fun _ => false) 0 hh v n q :=
      ⟨fun pk => (Prog.Calls.none _ 0).of_le fun x => by rcases x with (x | x | x | x) | x <;> simp [Scheme.Ask.onWorld],
        fit.hash, fit.value, fit.prove, fit.out⟩
    have p := (reductionsProper _ _ _ _ _ Y Unit R).2 U
    have h1 := hide _ _ _ (p.1 _) (zkR_fits (judged_fits R.costs_blank.inst R.costs_blank.root law b)) hn
    have h2 := codedExtracts S ℓ X M _ W₀ h _ _ _ _ (p.2 A) (forgeExt_fits fit)
    have h3 := unforgeable _ _ X M _ Y R U A q fit.out
    have z : stray R.T (R.forgeStray A) = 0 := tableExact _ _ _ _
    rw [u, z, hY, Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 by rw [← pow_succ']] at h3
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, ← add_assoc] at h1 h2
    linarith
end Vrf.Ring
