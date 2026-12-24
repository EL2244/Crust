import RedrawFloors.ChainTreeBound
import RedrawFloors.HashGraphEarly
import Mathlib.Data.Sym.Card
import Mathlib.Combinatorics.Pigeonhole
/-! Proposition 23 (iii) in the late game, and the encodings. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace Chain
open Tree (Node Balanced)
variable {w : ℕ} {K C V Y M S : Type} [Fintype K] [Inhabited V] {rV : Y → V} {enc : V → K → Fin (w + 1)}

def OpS (rV : Y → V) (enc : V → K → Fin (w + 1)) (a : HP 1 0 w 0 K Empty M → Y) (ms : List M) :
    Pos 1 0 w 0 K Empty → Prop
  | .ch _ _ g i => ∃ m ∈ ms, (enc (rV (a (.dig m))) g).rev ≤ i
  | _ => False
def Loc1 (enc : V → K → Fin (w + 1)) (out : V → V → (Pos 1 0 w 0 K Empty → V) → S) : Prop :=
  ∀ R d val H, (∀ g i, (enc d g).rev ≤ i → val (.ch u0 s0 g i) = H (.ch u0 s0 g i)) → out R d val = out R d H

omit [Fintype K] [Inhabited V] in
lemma opS_ok : OpOk (OpS (M := M) rV enc) where
  sm a b ms h1 h2 p := by
    cases p with
    | ch => exact exists_congr fun m => and_congr_right fun hm => by rw [(h2 m hm).2]
    | _ => rfl
  mono a ms m p H := by
    cases p with
    | ch => obtain ⟨m', h1, h2⟩ := H; exact ⟨m', List.mem_cons_of_mem _ h1, h2⟩
    | _ => exact H
  up a ms u s g i := fun ⟨m, h1, h2⟩ => ⟨m, h1, h2.trans Fin.castSucc_lt_succ.le⟩

omit [Inhabited V] in
lemma chains_closed : ∀ p ∈ (chains : Finset (Pos 1 0 w 0 K Empty)), ∀ q ∈ kids p, q ∈ chains := by
  intro p hp q hq
  obtain ⟨⟨g, i⟩, -, rfl⟩ := mem_image.1 hp
  induction i using Fin.cases <;> simp [kids] at hq
  exact hq ▸ mem_image_of_mem _ (mem_univ (g, _))

lemma sign1_spec {out : V → V → (Pos 1 0 w 0 K Empty → V) → S} (ho : Loc1 enc out)
    (z a) (f : Cell1 w K V M → Y) (m) (hf : ∀ p, f (cell rV (fun _ => i0) z a p) = a p) :
    (sign1 rV out (rV z) m).run f = out (rV (a (.salt m))) (rV (a (.dig m))) (HV rV a) ∧
    ∀ x, x ∈ (sign1 rV out (rV z) m).calls f ↔ x = cell rV (fun _ => i0) z a (pos x) ∧
      (pos x = .salt m ∨ pos x = .dig m ∨ ∃ p ∈ chains, pos x = .n p) := by
  obtain ⟨val, s, t⟩ := ev_hon (α := S) hf chains_closed
  have e1 := hf (.salt m)
  have e3 := hf (.dig m)
  simp only [cell] at e1 e3
  simp only [sign1, Q.run, Q.calls, e1, e3, (t _).1, (t _).2, List.mem_cons, List.not_mem_nil, or_false, hon_iff]
  refine ⟨ho _ _ _ _ fun g i _ => s _ (mem_image_of_mem _ (mem_univ (g, i))), fun x => ⟨?_, ?_⟩⟩
  · rintro (rfl | rfl | H)
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨H.1, Or.inr (Or.inr H.2)⟩
  · rintro ⟨e, H | H | H⟩
    · rw [H] at e; exact Or.inl e
    · rw [H] at e; exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨e, H⟩)

lemma sign1_depth (out : V → V → (Pos 1 0 w 0 K Empty → V) → S) (z) (m : M) :
    (sign1 rV out z m).Depth (Fintype.card K * (w + 1) + 2) :=
  ⟨by omega, fun _ => ⟨by omega, fun _ => (ev_depth _ _ (n := 0) _ card_image_le
    fun _ => by exact trivial).mono (by simp)⟩⟩

omit [Inhabited V] in
/-- With one signed message, the slot opens for its digest only. -/
lemma step1 [Nontrivial V] (hA : Anti enc) {z z' a} {ms : List M} {f val d}
    (one : ∀ m1 ∈ ms, ∀ m2 ∈ ms, m1 = m2) (ht : val (.mt u0 0 s0) = HV rV a (.mt u0 0 s0))
    (fit : ∀ p ∈ path u0 s0 (enc d), val p = rV (f (.node p (inp z' val p))))
    (ok : ∀ p ∈ path u0 s0 (enc d), Ok rV (fun _ => i0) (OpS rV enc) z a ms f (.node p (inp z' val p))) :
    ∃ m ∈ ms, rV (a (.dig m)) = d := by
  have k := level_ok ht fit ok
  obtain ⟨g, m, h1, -⟩ : ∃ g, OpS rV enc a ms (.ch u0 s0 g (enc d g).rev) := by
    by_contra hn
    obtain ⟨y, hy⟩ := exists_ne d
    exact hy (hA d y fun g => by rw [(k g).resolve_right fun o => hn ⟨g, o⟩]; exact Fin.zero_le _).symm
  refine ⟨m, h1, (hA _ _ fun g => ?_).symm⟩
  rcases k g with e | ⟨m', h2, h3⟩
  · rw [e]; exact Fin.zero_le _
  · rw [one m h1 m' h2]; exact Fin.rev_le_rev.1 h3

variable [Fintype V] [Fintype Y] [Nonempty Y] [Fintype M] [Nonempty M]

/-- What both forms share. -/
lemma slot_of (hV : Balanced rV) (sc : Scheme (Cell1 w K V M) Y M Y Unit V V S)
    {out : V → V → (Pos 1 0 w 0 K Empty → V) → S} (ho : Loc1 enc out) (mu : ∀ x, sc.μ x = Law.unif Y)
    (c0 : sc.coin0 = Law.unif Y) (hg : sc.Gen = gen rV) (hs : ∀ z m r, sc.Sign z m r = sign1 rV out z m)
    {v} (hv : ∀ k m s, (sc.Ver k m s).Depth v)
    (hc : ∀ z H R m f, (∀ p, rV (f (.node p (inp z H p))) = H p) →
      (sc.Ver (H (.mt u0 0 s0)) m (out R (rV (f (.dig R i0 m))) H)).run f = true)
    (fg : ∀ z a (ms : List M) m s f, (∀ m1 ∈ ms, ∀ m2 ∈ ms, m1 = m2) →
      (sc.Ver (HV rV a (.mt u0 0 s0)) m s).run f = true →
      (∀ x ∈ (sc.Ver (HV rV a (.mt u0 0 s0)) m s).calls f, Ok rV (fun _ => i0) (OpS rV enc) z a ms f x) →
      ∃ R, .dig R i0 m ∈ (sc.Ver (HV rV a (.mt u0 0 s0)) m s).calls f ∧
        ∃ m' ∈ ms, rV (a (.dig m')) = rV (f (.dig R i0 m))) :
    sc.Bounds (Fintype.card K * (w + 1) + 2) (Fintype.card K * (w + 1) + 2) v ∧ (∀ z f ρ, sc.Acc z f ρ f) ∧
      (sc.ForgeBound 1 fun T => (T + v : ℕ) * (2 / Fintype.card V)) ∧
      sc.AnyBound 1 fun T => (T + v : ℕ) * (2 / Fintype.card V) := by
  let F := frame (rV := rV) (rI := fun _ => i0) sc
    (fun y (_ : Unit) => rV y) True
    (fun _ m q => q = .salt m ∨ q = .dig m ∨ ∃ p ∈ chains, q = .n p)
    (fun a m => out (rV (a (.salt m))) (rV (a (.dig m))) (HV rV a)) (opS_ok (enc := enc)) mu c0 hg
    (fun z a f m r hf => hs _ m r ▸ sign1_spec ho z a f m hf)
    (fun a b ms m hm H => by
      rw [H (.salt m) hm, H (.dig m) hm]
      exact ho _ _ _ _ fun g i hi => congrArg rV (H (.n _) (Or.inr ⟨m, hm, hi⟩)))
    fun z a ms m s f _ o h1 h2 => by
      obtain ⟨R, a1, m', a2, a3⟩ := fg z a ms m s f (fun m1 b1 m2 b2 => o trivial m1 b1 m2 b2 rfl) h1 h2
      exact ⟨_, a1, _, rfl, fun _ => ⟨m', a2, rfl, a3⟩⟩
  have hI : Balanced F.rI := fun d => by simp [ind_pos (Subsingleton.elim _ d)]
  have hD : Balanced F.rD := fun d => by
    have : ∀ y, (F.rD y = d) = (rV y = d ()) := fun y =>
      propext ⟨fun e => congrFun e (), fun e => funext fun _ => e⟩
    simp only [this, hV (d ())]; simp
  have e : Graph.cc V V Unit 1 = 2 / Fintype.card V := by simp [Graph.cc, Graph.cv]; ring
  refine ⟨⟨fun z => hg ▸ (gen_depth z).mono (by simp [nodeCost]), fun z m r => hs z m r ▸ sign1_depth _ z m, hv⟩,
    complete_of F fun z a f m hf => ?_, F.forgeBound fun T lit A hA => ?_, e ▸ F.sound_any hV hI (by convert hD) hv ?_⟩
  · have := hc (rV z) (HV rV a) (rV (a (.salt m))) m f fun p => congrArg rV (hf (.n p))
    rwa [show f (.dig (rV (a (.salt m))) i0 m) = a (.dig m) from hf (.dig m)] at this
  · exact (F.sound (r := 1) hV hI (by convert hD) ⟨fun _ => le_rfl, hv⟩ 1 T lit A hA).trans (le_of_eq (by simp [e]))
  · rintro a i m p (rfl | rfl | ⟨p, hp, rfl⟩) ⟨q, h1, h2⟩
    · cases h1
    · cases h1; cases h2
    · obtain ⟨⟨g, i⟩, -, rfl⟩ := mem_image.1 hp
      induction i using Fin.cases with
      | zero => cases h1
      | succ i =>
        cases h1
        rcases h2 with h2 | ⟨_, h2, _⟩
        · exact (Fin.castSucc_lt_last i).ne h2
        · cases h2

theorem slot_forge_bound : SlotForgeBound := by
  intro w K V Y M _ _ _ _ _ _ _ _ rV enc D k hV hA hD hk
  subst hk
  refine ⟨slot_of (enc := enc) hV _ (out := fun R d val => (R, fun g => val (.ch u0 s0 g (enc d g).rev)))
    (fun R d val H e => by simp only [e _ _ le_rfl]) (fun _ => rfl) rfl rfl
    (fun _ _ _ => rfl) (fun pk m s => ⟨by omega, fun _ => (ev_depth _ _ (n := 0) _ (card_path (hD _))
      fun _ => by exact trivial).mono (by omega)⟩) (fun z H R m f hH => ?_) fun z a ms m s f o h1 h2 => ?_, fun C _ lst hl => ?_⟩
  · obtain ⟨val, so, t⟩ := ev_spec (α := Bool) rV default f (path u0 s0 (enc (rV (f (.dig R i0 m)))))
      (put (fun g => H (.ch u0 s0 g (enc (rV (f (.dig R i0 m))) g).rev), default))
    refine (t _).1.trans (decide_eq_true (path_hon (s := s0) (e := enc (rV (f (.dig R i0 m)))) hH ?_))
    convert so
  · obtain ⟨val, so, t⟩ := ev_spec (α := Bool) rV default f (path u0 s0 (enc (rV (f (.dig s.1 i0 m)))))
      (put (s.2, default))
    simp only [SLOT, Q.run, Q.calls, List.mem_cons, (t _).1, (t _).2, decide_eq_true_eq] at h1 h2 ⊢
    exact ⟨s.1, Or.inl rfl, step1 hA o h1 so.1 fun p hp => h2 _ (Or.inr (Or.inl ⟨p, hp, rfl⟩))⟩
  have run : ∀ pk m R d x f, ((SLOTF rV enc lst M).Ver pk m (R, d, x)).run f = true ↔ rV (f (.dig R i0 m)) = d ∧
      Fits rV (path u0 s0 (enc d)) (lev lst d s0 (x, default, fun _ => pk)) f := fun pk m R d x f => by
    simp only [SLOTF, check_run]
    rw [if_pos (by simp), fits_cut subset_union_right]
  obtain ⟨b1, b2⟩ := slot_of (enc := enc) hV (SLOTF rV enc lst M)
    (out := fun R d val => (R, d, fun a => val (.ch u0 s0 (lst d a).1 (lst d a).2)))
    (fun R d val H e => by simp only [fun a => e _ _ ((hl d _ _).2 ⟨a, rfl⟩)]) (fun _ => rfl) rfl rfl
    (fun _ _ _ => rfl) (v := D + 2) (fun pk m ⟨R, d, x⟩ => check_depth _ _ ((card_union_le _ _).trans ((add_le_add
      (card_singleton _).le (card_image_le.trans (card_path (hD _)))).trans (by omega))))
    (fun z H R m f hH => (run ..).2 ⟨rfl, fits_lev hl hH (fun i => i.elim0) fun i => by
      rw [Subsingleton.elim (cut i s0) s0, Fin.eq_zero i]⟩)
    fun z a ms m ⟨R, d, x⟩ f o h1 h2 => by
      obtain ⟨rfl, a2⟩ := (run ..).1 h1
      simp only [SLOTF, check_calls, mem_union, mem_singleton] at h2 ⊢
      exact ⟨R, Or.inl rfl, step1 hA o (by simp [lev, Subsingleton.elim (cut _ s0) s0]) a2
        fun p hp => h2 _ (Or.inr (mem_image_of_mem _ hp))⟩
  exact ⟨b1, fun pk m ⟨R, d, x⟩ f g => by ext y; simp only [SLOTF, List.mem_toFinset, check_calls], b2⟩

omit [Fintype V] [Inhabited V] in
lemma anti_of_sum {D} (hi : Function.Injective enc) (hD : ∀ x, ∑ g, (enc x g : ℕ) = D) : Anti enc :=
  fun x y H => hi (funext fun g => Fin.ext ((sum_eq_sum_iff_of_le (f := fun g => (enc x g : ℕ)) fun g _ => H g).1 ((hD x).trans (hD y).symm) g
    (mem_univ g)))

theorem constSumExists : ConstSumExists := by
  intro w K V _ _ H
  obtain ⟨D, -, hD⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := (univ : Finset (K → Fin (w + 1))))
    (t := range (Fintype.card K * w + 1)) (f := fun e => ∑ g, (e g : ℕ)) (n := Fintype.card V)
    (fun e _ => mem_range.2 (Nat.lt_succ_of_le ((sum_le_card_nsmul _ _ w fun g _ => Nat.le_of_lt_succ (e g).2))))
    ⟨0, by simp⟩ (by simpa [mul_comm] using H)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V)
    (β := (univ.filter fun e : K → Fin (w + 1) => ∑ g, (e g : ℕ) = D)) (by rwa [Fintype.card_coe])
  have s : ∀ x, ∑ g, ((e x).1 g : ℕ) = D := fun x => (mem_filter.1 (e x).2).2
  exact ⟨fun x => (e x).1, D, anti_of_sum (Subtype.val_injective.comp e.injective) s, s⟩

theorem listsExist : ListsExist := by
  intro w D K C V _ _ _ enc hD hC
  have : ∀ x, ∃ l : C → K × Fin (w + 1), ∀ g i, (enc x g).rev ≤ i ↔ ∃ a, l a = (g, i) := fun x => by
    let T := univ.filter fun a : K × Fin (w + 1) => (enc x a.1).rev ≤ a.2
    have hT : T.card ≤ Fintype.card C := by
      refine le_trans ?_ ((add_le_add_right (hD x) _).trans hC)
      rw [card_filter, Fintype.sum_prod_type, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
      refine sum_le_sum fun g _ => ?_
      dsimp only
      rw [← card_filter, filter_le_eq_Ici, Fin.card_Ici]
      have := (enc x g).2
      simp; omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := T) (β := C) (by simpa using hT)
    have : Nonempty T := ⟨⟨(Classical.arbitrary K, Fin.last w), by simp [T, Fin.le_last]⟩⟩
    refine ⟨fun a => (Function.invFun e a).1, fun g i => ⟨fun H => ⟨e ⟨(g, i), by simpa [T] using H⟩, ?_⟩, ?_⟩⟩
    · simp only [Function.leftInverse_invFun e.injective _]
    · rintro ⟨a, ha⟩
      have := (mem_filter.1 (Function.invFun e a).2).2
      simp only at ha
      rwa [ha] at this
  choose lst hl using this
  exact ⟨lst, hl⟩

lemma card_tall {K : Type} [Fintype K] [DecidableEq K] (j w : ℕ) :
    (Finset.univ.filter fun s : Sym K (j + (w + 1)) => ∃ g, w < s.1.count g).card
      ≤ Fintype.card K * Fintype.card (Sym K j) := by
  rw [← Fintype.card_prod, ← Finset.card_univ]
  refine Finset.card_le_card_of_surjOn (fun p : K × Sym K j => p.2.append (Sym.replicate (w + 1) p.1)) fun s hs => ?_
  obtain ⟨g, hg⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 (Nat.succ_le_of_lt hg))
  have c := congrArg Multiset.card ht
  rw [s.2, Multiset.card_add, Multiset.card_replicate] at c
  exact ⟨(g, ⟨t, by omega⟩), Finset.mem_coe.2 (Finset.mem_univ _), Subtype.ext (ht.trans (add_comm _ _)).symm⟩

lemma choose_half (k : ℕ) : ∀ i j, j + i < k → 2 ^ i * (k + j - 1).choose j ≤ (k + (j + i) - 1).choose (j + i)
  | 0, j, _ => by simp
  | i + 1, j, h => by
      have a := choose_half k i j (by omega)
      have b := Nat.add_one_mul_choose_eq (k + (j + i) - 1) (j + i)
      rw [show k + (j + (i + 1)) - 1 = k + (j + i) - 1 + 1 by omega, ← add_assoc j]
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos (j + i))
      rw [← b]
      calc _ = 2 * (j + i + 1) * (2 ^ i * (k + j - 1).choose j) := by simp only [Nat.succ_eq_add_one]; ring
        _ ≤ _ := Nat.mul_le_mul (by omega) a

/-- V has an anti encoding by depth vectors that add up to k once it fits beside those with a depth above w. -/
lemma sumK_of_count {k w : ℕ} {V : Type} [Fintype V]
    (H : Fintype.card V + (Finset.univ.filter fun s : Sym (Fin k) k => ∃ g, w < s.1.count g).card
      ≤ (2 * k - 1).choose k) :
    ∃ enc : V → Fin k → Fin (w + 1), Anti enc ∧ ∀ x, ∑ g, (enc x g : ℕ) = k := by
  let T := Finset.univ.filter fun s : Sym (Fin k) k => ¬ ∃ g, w < s.1.count g
  have tot : Fintype.card (Sym (Fin k) k) = (2 * k - 1).choose k := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin, ← two_mul]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Sym (Fin k) k)))
    fun s => ∃ g, w < s.1.count g
  rw [Finset.card_univ, tot] at this
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V) (β := T) (by rw [Fintype.card_coe]; simp only [T]; omega)
  let enc : V → Fin k → Fin (w + 1) := fun x g =>
    ⟨(e x).1.1.count g, Nat.lt_succ_of_le (not_lt.1 fun h => (Finset.mem_filter.1 (e x).2).2 ⟨g, h⟩)⟩
  have s : ∀ x, ∑ g, (enc x g : ℕ) = k := fun x =>
    (Multiset.sum_count_eq_card fun _ _ => Finset.mem_univ _).trans (e x).1.2
  exact ⟨enc, anti_of_sum (fun x y E => e.injective (Subtype.ext (Subtype.ext (Multiset.ext.2 fun g =>
    congrArg Fin.val (congrFun E g))))) s, s⟩

lemma card_tall_fin {k j w : ℕ} (hj : k = j + (w + 1)) :
    (Finset.univ.filter fun s : Sym (Fin k) k => ∃ g, w < s.1.count g).card ≤ k * (k + j - 1).choose j := by
  have a := card_tall (K := Fin k) j w
  rw [← hj, Sym.card_sym_eq_choose, Fintype.card_fin] at a
  convert a

theorem sumKShort : SumKShort := by
  intro k w V _ hw H
  have bad : 2 * (Finset.univ.filter fun s : Sym (Fin k) k => ∃ g, w < s.1.count g).card ≤ (2 * k - 1).choose k := by
    by_cases hk : k ≤ w
    · rw [Finset.filter_false_of_mem fun s _ ⟨g, hg⟩ => by
        have := (Multiset.count_le_card g s.1).trans s.2.le; omega]
      simp
    obtain ⟨j, hj⟩ : ∃ j, k = j + (w + 1) := ⟨k - (w + 1), by omega⟩
    have b := choose_half k w j (by omega)
    have c : (k + (j + w) - 1).choose (j + w) ≤ (2 * k - 1).choose k := by
      have e : ∀ a i, a.choose i ≤ (a + 1).choose (i + 1) := fun a i => by
        rw [Nat.choose_succ_succ']; exact Nat.le_add_right _ _
      convert e (k + (j + w) - 1) (j + w) using 2 <;> omega
    calc _ ≤ 2 * k * (k + j - 1).choose j := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (card_tall_fin hj)
      _ ≤ _ := (Nat.mul_le_mul_right _ hw).trans (b.trans c)
  exact sumK_of_count (by omega)
end Chain
end PlainSigFloors
#print axioms PlainSigFloors.Chain.slot_forge_bound
#print axioms PlainSigFloors.Chain.constSumExists
#print axioms PlainSigFloors.Chain.listsExist
#print axioms PlainSigFloors.Chain.sumKShort
