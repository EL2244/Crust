import RedrawFloors.HashGraphSound
import RedrawFloors.AnytimeGame
/-! One signature with early redraws, when every cell that the signer reads has a secret input. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
section
variable {X Y M R0 R SK PK S : Type}
def Any.late : Any X Y M S → LateR X Y M S
  | .giveup => .giveup
  | .out m s => .out m s
  | .query x k => .query x fun y => (k y).late
  | .sample x k => .sample x fun y => (k y).late
  | .rewind x y k => .rewind x y fun b => (k b).late
  | .sign _ _ => .giveup
  | @Any.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).late
lemma Any.late_calls (a : Any X Y M S) : ∀ T, a.Calls 0 T → a.late.Calls T := by
  induction a with
  | giveup => exact fun _ _ => trivial
  | out => exact fun _ _ => trivial
  | sign => exact fun _ _ => trivial
  | coin Ω L k ih => exact fun _ h ω => ih ω _ (h ω)
  | query _ _ ih => exact fun _ h => ⟨h.1, fun y => ih y _ (h.2 y)⟩
  | sample _ _ ih => exact fun _ h => ⟨h.1, fun y => ih y _ (h.2 y)⟩
  | rewind _ _ _ ih => exact fun _ h => ⟨h.1, fun y => ih y _ (h.2 y)⟩
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
  (sc : Scheme X Y M R0 R SK PK S)
lemma Scheme.winAny_late (sk pk ms) (a : Any X Y M S) : ∀ T f tab, a.Calls 0 T →
    sc.winAny sk pk a f ms tab = sc.wLG True pk ms a.late f tab := by
  induction a with
  | giveup => exact fun _ _ _ _ => rfl
  | out => exact fun _ _ _ _ => rfl
  | sign => exact fun _ _ _ h => absurd h.1 (by omega)
  | coin Ω L k ih => intro T f t h; simp only [winAny, Any.late, wLG, fun ω => ih ω T f t (h ω)]
  | query _ _ ih =>
    intro T f t h
    simp only [winAny, Any.late, wLG, if_true, List.singleton_append, fun y f t => ih y _ f t (h.2 y)]
  | sample _ _ ih => intro T f t h; simp only [winAny, Any.late, wLG, fun y f t => ih y _ f t (h.2 y)]
  | rewind _ _ _ ih => intro T f t h; simp only [winAny, Any.late, wLG, fun y f t => ih y _ f t (h.2 y)]
lemma Scheme.winAny_01 (sk pk) (a : Any X Y M S) : ∀ f ms tab,
    0 ≤ sc.winAny sk pk a f ms tab ∧ sc.winAny sk pk a f ms tab ≤ 1 := by
  induction a with
  | giveup => intro f m t; simp [winAny]
  | out => intro f m t; exact ⟨ind_nonneg _, ind_le_one _⟩
  | query x k ih => intro f m t; exact ih _ _ _ _
  | rewind x y k ih => intro f m t; simp only [winAny]; split_ifs <;> exact ih _ _ _ _
  | sample _ _ ih => intro f m t; exact ⟨Law.E_nonneg _ fun _ => (ih ..).1, Law.E_le _ fun _ => (ih ..).2⟩
  | sign _ _ ih => intro f m t; exact ⟨Law.E_nonneg _ fun _ => (ih ..).1, Law.E_le _ fun _ => (ih ..).2⟩
  | coin _ _ _ ih => intro f m t; exact ⟨Law.E_nonneg _ fun _ => (ih ..).1, Law.E_le _ fun _ => (ih ..).2⟩
end

namespace Graph
open Tree (U Balanced ovl over_upd cast_T)
variable {P X V Y M I K B SK PK S : Type} [Fintype P] [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y]
  [Fintype M] [Nonempty M] [Fintype I] [Fintype K] [Fintype B]
namespace Frame
variable {F : Frame P X V Y M I K B SK PK S} {r v : ℕ}

lemma any (hV : Balanced F.rV) (hI : Balanced F.rI) (hD : Balanced F.rD)
    (hv' : (F.once → r ≤ 1) ∧ ∀ k m s, (F.sc.Ver k m s).Depth v)
    (hid : ∀ a i m p, F.SG i m p → ¬ F.Opn a [] p) (pk : PK) (a : Any X Y M S) :
    ∀ (T : ℕ) sn smp (own : List (X × Y)) (ov : X → Option Y)
      (tb : Wd P X Y → List (X × Y)) (W : Wd P X Y → ℝ),
    a.Calls 1 T → F.WI [] sn W → (∀ ω, W ω ≠ 0 → F.pkH (hv ω) = pk) →
    (∀ ω x y, (x, y) ∈ tb ω ↔ (x, y) ∈ own ∨ (True ∧ F.HR ω [] x ∧ y = F.prog ω x)) →
    (∀ ω, W ω ≠ 0 → ∀ x y, (x, y) ∈ own ∨ ov x = some y → F.Safe ω [] sn smp x y) →
    ((PW P X Y).E fun ω => W ω * (ind (∀ x, ov x ≠ none → ¬ F.bad ω [] x) *
        F.sc.winAny (F.skH (ω .z)) pk a (over ov (F.prog ω)) [] (tb ω)))
      ≤ (PW P X Y).E fun ω => W ω * (F.Phi r [] sn smp 1 ω + ((T + v : ℕ) : ℝ) * cc V B K r) := by
  have w0 := fun sk a f ms t => (F.sc.winAny_01 sk pk a f ms t).1
  have w1 := fun (p : Prop) sk a f ms t => mul_le_one₀ (ind_le_one p) (w0 sk a f ms t) (F.sc.winAny_01 sk pk a f ms t).2
  have w2 := fun (p : Prop) sk a f ms t => mul_nonneg (ind_nonneg p) (w0 sk a f ms t)
  have more : ∀ (ω : Wd P X Y) (ov : X → Option Y) x y, ¬ F.bad ω [] x → ind (∀ x, ov x ≠ none → ¬ F.bad ω [] x)
      ≤ ind (∀ x', Function.update ov x (some y) x' ≠ none → ¬ F.bad ω [] x') := fun ω ov x y hb =>
    ind_mono fun H x' h' => by
      by_cases e : x' = x
      · exact e ▸ hb
      · exact H x' (by rwa [Function.update_of_ne e] at h')
  induction a with
  | giveup =>
    intro T sn smp own ov tb W _ h hk ht hs
    exact (Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (w0 ..) (ind_le_one _))
      (h.nn ω)).trans (late hV hD hv' [] 1 pk .giveup T sn smp own ov tb W trivial h hk ht hs)
  | out m s =>
    intro T sn smp own ov tb W _ h hk ht hs
    exact (Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (w0 ..) (ind_le_one _))
      (h.nn ω)).trans (late hV hD hv' [] 1 pk (.out m s) T sn smp own ov tb W trivial h hk ht hs)
  | query x k ih =>
    intro T sn smp own ov tb W hc h hk ht hs
    rw [cast_T hc.1]
    refine call hV hD h x 1 _ (fun ω => over ov (F.idl ω []) x) _
      (fun y ω => ind (∀ x, ov x ≠ none → ¬ F.bad ω [] x) *
        F.sc.winAny (F.skH (ω .z)) pk (k y) (over ov (F.prog ω)) [] ((x, y) :: tb ω))
      (fun ω => w1 ..) (fun y ω => w2 ..)
      (fun ω _ hb => by simp only [Scheme.winAny, over, idl, if_neg hb, le_refl]) fun y => ?_
    refine ih y (T - 1) _ smp ((x, y) :: own) ov _ _ (hc.2 y)
      (h.mul (fun _ _ H => H.of_insert) _ (fun _ _ H => by
        simp only [over, H.idl (mem_insert_self _ _)]) y) (fun ω hW => hk ω (left_ne_zero_of_mul hW))
      (fun ω x' y' => by simp only [List.mem_cons, ht, or_assoc]) fun ω hW x' y' H => ?_
    have hW1 := left_ne_zero_of_mul hW
    have hy : over ov (F.idl ω []) x = y := by
      by_contra e; exact right_ne_zero_of_mul hW (ind_neg e)
    rw [List.mem_cons, or_assoc] at H
    rcases H with H | H
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj H
      exact hy ▸ safe_read (fun _ _ e => hs ω hW1 _ _ (Or.inr e)) x'
    · exact (hs ω hW1 _ _ H).mono (subset_insert _ _) (List.Subset.refl _)
  | sample x k ih =>
    intro T sn smp own ov tb W hc h hk ht hs
    rw [cast_T hc.1]
    have a := Law.E_mono (Law.unif Y) fun y => ih y (T - 1) sn ((x, y) :: smp) ((x, y) :: own)
      (Function.update ov x (some y)) (fun ω => (x, y) :: tb ω) W (hc.2 y) h hk
      (fun ω x' y' => by simp only [List.mem_cons, ht, or_assoc]) fun ω hW x' y' H => by
        by_cases e : (x', y') = (x, y)
        · exact Or.inr (Or.inr (e ▸ List.mem_cons_self))
        refine (hs ω hW _ _ (H.imp (fun H => by simpa [e] using H) fun H => ?_)).mono (Subset.refl _)
          (List.subset_cons_self _ _)
        by_cases e2 : x' = x
        · subst e2; simp_all
        · rwa [Function.update_of_ne e2] at H
    rw [Law.E_comm, Law.E_comm (Law.unif Y)] at a
    have b := badE hV h x
    have c := add_le_add b a
    rw [← Law.E_add, ← Law.E_add] at c
    refine le_trans (Law.E_mono _ fun ω => ?_) (c.trans (Law.E_mono _ fun ω => ?_))
    · rw [Law.E_mul, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (h.nn ω)
      by_cases hb : F.bad ω [] x
      · rw [ind_pos hb]; exact (w1 ..).trans (le_add_of_nonneg_right (Law.E_nonneg _ fun _ => w2 ..))
      · rw [ind_neg hb, zero_add, Scheme.winAny, F.mu, ← Law.E_mul]
        exact Law.E_mono _ fun y => by
          rw [over_upd]; exact mul_le_mul_of_nonneg_right (more ω ov x y hb) (w0 ..)
    · rw [Law.E_mul, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (h.nn ω)
      have a := psi_avg (r := r) hV hD (ω .z) (hv ω) [] x
      simp only [Phi, List.map_cons, List.sum_cons, Law.E_add, Law.E_const]
      have : cc V B K r = 1 / Fintype.card V + cv V B K r := rfl
      linarith
  | rewind x y k ih =>
    intro T sn smp own ov tb W hc h hk ht hs
    rw [cast_T hc.1]
    refine call hV hD h x 1 _ (fun ω => decide ((x, y) ∈ own ∨
        (True ∧ ¬ F.bad ω [] x ∧ F.HR ω [] x ∧ y = F.prog ω x))) _
      (fun b ω => ind (∀ x', (if b = true then Function.update ov x (some y) else ov) x' ≠ none → ¬ F.bad ω [] x') *
        F.sc.winAny (F.skH (ω .z)) pk (k b)
        (over (if b = true then Function.update ov x (some y) else ov) (F.prog ω)) [] (tb ω))
      (fun ω => w1 ..) (fun y ω => w2 ..) (fun ω _ hb => ?_) fun b => ?_
    · have e : ((x, y) ∈ own ∨ (True ∧ ¬ F.bad ω [] x ∧ F.HR ω [] x ∧ y = F.prog ω x))
          ↔ (x, y) ∈ tb ω := by rw [ht]; simp only [hb, not_false_iff, true_and]
      simp only [Scheme.winAny, over_upd]
      by_cases hm : (x, y) ∈ tb ω
      · rw [if_pos hm, decide_eq_true (e.2 hm), if_pos rfl]
        exact mul_le_mul_of_nonneg_right (more ω ov x y hb) (w0 ..)
      · rw [if_neg hm, decide_eq_false (mt e.1 hm), if_neg Bool.false_ne_true]
    refine ih b (T - 1) _ smp own _ tb _ (hc.2 b)
      (h.mul (fun _ _ H => H.of_insert) _ (fun _ _ H => by
        rw [decide_eq_decide]
        exact or_congr Iff.rfl (and_congr Iff.rfl ⟨H.symm.HR, H.HR⟩)) b)
      (fun ω hW => hk ω (left_ne_zero_of_mul hW)) ht fun ω hW x' y' H => ?_
    have hW1 := left_ne_zero_of_mul hW
    refine Safe.mono (sn := sn) ?_ (subset_insert _ _) (List.Subset.refl _)
    rcases H with H | H
    · exact hs ω hW1 _ _ (Or.inl H)
    split_ifs at H with hb
    swap
    · exact hs ω hW1 _ _ (Or.inr H)
    by_cases e2 : x' = x
    · subst e2 hb
      have : y' = y := by simpa using H.symm
      subst this
      have hy := of_decide_eq_true (by_contra fun e => right_ne_zero_of_mul hW (ind_neg e))
      rcases hy with hy | hy
      · exact hs ω hW1 _ _ (Or.inl hy)
      · exact Or.inl ⟨hy.2.2.1.1, by_contra fun c => hy.2.1 ⟨hy.2.2.1.1, c⟩⟩
    · rw [Function.update_of_ne e2] at H; exact hs ω hW1 _ _ (Or.inr H)
  | sign m k _ =>
    intro T sn smp own ov tb W hc h hk ht hs
    have a := Law.tc_split (PW P X Y) (fun ω => F.sigH (hv ω) m) W _
      (fun s ω => F.sc.wLG True pk [m] (k s).late (over ov (F.prog ω))
        ((((F.sc.Sign (F.skH (ω .z)) m ()).calls (F.prog ω)).map fun x => (x, F.prog ω x)) ++ tb ω)) fun s =>
      late (r := r) hV hD hv' [m] 0 pk (k s).late T sn smp own ov _ _ ((k s).late_calls _ (hc.2 s))
        (h.mul (fun _ _ H => H.of_cons) _ (fun _ _ H => F.sig_sm _ _ _ _ List.mem_cons_self H.hv) s)
        (fun ω hW => hk ω (left_ne_zero_of_mul hW))
        (fun ω x y => by
          simp only [List.mem_append, ht, HR, List.mem_map, Prod.mk.injEq, true_and, List.not_mem_nil, false_and,
            exists_false, or_false, List.mem_singleton, exists_eq_left,
            F.sign_calls (ω .z) (hv ω) (F.prog ω) m () (F.prog_cell ω)]
          constructor
          · rintro (⟨z, h1, rfl, rfl⟩ | H | H)
            · exact Or.inr ⟨⟨h1.1, Or.inr h1.2⟩, rfl⟩
            · exact Or.inl H
            · exact Or.inr ⟨⟨H.1.1, Or.inl H.1.2⟩, H.2⟩
          · rintro (H | ⟨⟨H0, H | H⟩, rfl⟩)
            · exact Or.inr (Or.inl H)
            · exact Or.inr (Or.inr ⟨⟨H0, H⟩, rfl⟩)
            · exact Or.inl ⟨x, ⟨H0, H⟩, rfl, rfl⟩)
        fun ω hW x y H => (hs ω (left_ne_zero_of_mul hW) x y H).imp (fun H => ⟨H.1, H.2.mono m⟩) id
    have b := signE (r := r) (smp := smp) hI h m 0
    refine le_trans (Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left ?_ (h.nn ω)) (a.trans ?_)
    · by_cases nb : ∀ x, ov x ≠ none → ¬ F.bad ω [] x
      · have e : ∀ x ∈ (F.sc.Sign (F.skH (ω .z)) m ()).calls (F.prog ω), over ov (F.prog ω) x = F.prog ω x :=
          fun x hx => by
            have := (F.sign_calls (ω .z) (hv ω) (F.prog ω) m () (F.prog_cell ω) x).1 hx
            rw [over, of_not_not fun c => nb x c ⟨this.1, hid _ _ _ _ this.2⟩]; rfl
        obtain ⟨e1, e2⟩ := Q.congr _ e
        rw [ind_pos nb, one_mul, Scheme.winAny]
        refine Law.E_le _ fun u => le_of_eq ?_
        rw [e1, e2, F.sign_run _ _ _ m u (F.prog_cell ω), F.sc.winAny_late _ _ _ _ _ _ _ (hc.2 _),
          List.map_congr_left fun x hx => by rw [e x hx]]
      · rw [ind_neg nb, zero_mul]; exact (Scheme.wLG_01 ..).1
    · simp only [mul_add, Law.E_add]; linarith
  | coin Ω L k ih =>
    intro T sn smp own ov tb W hc h hk ht hs
    simp only [Scheme.winAny, ← Law.E_mul]
    rw [Law.E_comm]
    exact Law.E_le _ fun c => ih c T sn smp own ov tb W (hc c) h hk ht hs

variable (F) in
theorem sound_any (hV : Balanced F.rV) (hI : Balanced F.rI) (hD : Balanced F.rD)
    (hv' : ∀ k m s, (F.sc.Ver k m s).Depth v) (hid : ∀ a i m p, F.SG i m p → ¬ F.Opn a [] p) :
    F.sc.AnyBound 1 fun T => ((T + v : ℕ) : ℝ) * cc V B K 1 := fun T A hA => by
  have e := F.reparam fun z f => F.sc.winAny (F.sc.sk z f) (F.sc.pk z f) (A (F.sc.pk z f)) f []
    (((F.sc.Gen z).calls f).map fun x => (x, f x))
  have e0 : F.sc.μ = fun _ => Law.unif Y := funext F.mu
  rw [Scheme.advAny, Scheme.EW, F.coin0, e0]
  refine le_trans (le_of_eq e) ?_
  simp only [Scheme.sk, Scheme.pk, fun ω : Wd P X Y => F.gen_run (ω .z) (hv ω) (F.prog ω) (F.prog_cell ω)]
  have h1 : F.WI ([] : List M) ∅ fun _ => (1 : ℝ) := ⟨fun _ => zero_le_one, fun _ _ _ => rfl⟩
  have a := Law.tc_split (PW P X Y) (fun ω => F.pkH (hv ω)) (fun _ => 1) _
    (fun pk ω => ind (∀ x, (fun _ => none : X → Option Y) x ≠ none → ¬ F.bad ω [] x) *
      F.sc.winAny (F.skH (ω .z)) pk (A pk) (over (fun _ => none) (F.prog ω)) []
      (((F.sc.Gen (ω .z)).calls (F.prog ω)).map fun x => (x, F.prog ω x))) fun pk =>
    any (r := 1) hV hI hD ⟨fun _ => le_rfl, hv'⟩ hid pk (A pk) T ∅ [] [] _ _ _ (hA pk)
      (h1.mul (fun _ _ H => H) _ (fun _ _ H => F.pk_sm _ _ _ H.hv) pk)
      (fun ω hW => by_contra fun c => right_ne_zero_of_mul hW (ind_neg c))
      (fun ω x y => by
        simp only [HR, List.mem_map, Prod.mk.injEq, true_and, List.not_mem_nil,
          false_and, exists_false, or_false, false_or, F.gen_calls (ω .z) (hv ω) (F.prog ω) (F.prog_cell ω)]
        exact ⟨fun ⟨z, h1, h2, h3⟩ => h2 ▸ ⟨h1, h3.symm⟩, fun H => ⟨x, H.1, rfl, H.2.symm⟩⟩)
      fun ω _ x y H => by simp at H
  simp only [one_mul, ne_eq, not_true, false_imp_iff, implies_true, ind_pos] at a
  refine a.trans (Law.E_le _ fun ω => le_of_eq ?_)
  simp [Phi, Ov, Dl, ovl]
end Frame
end Graph
end PlainSigFloors
