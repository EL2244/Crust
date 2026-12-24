import RedrawFloors.HashGraphEvents
/-! Security of a scheme on a graph of cells, with an adaptive verifier. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace Graph
open Tree (U Balanced cov_one ovl ovl_nonneg over_upd cast_T)
variable {P X V Y M I K B SK PK S : Type} [Fintype P] [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y]
  [Fintype M] [Nonempty M] [Fintype I] [Fintype K] [Fintype B]
namespace Frame
variable {F : Frame P X V Y M I K B SK PK S} {r v : ℕ} {lit : Prop}

omit [Nonempty M] in
/-- One call at x: pay for a bad cell and for a new background value, then split by the answer. -/
lemma call {β : Type} (hV : Balanced F.rV) (hD : Balanced F.rD) {ms sn smp} {W : Wd P X Y → ℝ}
    (h : F.WI ms sn W) (x) (N : ℕ) (t : ℝ) (A : Wd P X Y → β) (Z : Wd P X Y → ℝ)
    (G : β → Wd P X Y → ℝ) (Z1 : ∀ ω, Z ω ≤ 1) (G0 : ∀ b ω, 0 ≤ G b ω)
    (hZ : ∀ ω, W ω ≠ 0 → ¬ F.bad ω ms x → Z ω ≤ G (A ω) ω)
    (ih : ∀ b, ((PW P X Y).E fun ω => W ω * ind (A ω = b) * G b ω) ≤ (PW P X Y).E fun ω =>
      W ω * ind (A ω = b) * (F.Phi r ms (insert x sn) smp N ω + t * cc V B K r)) :
    ((PW P X Y).E fun ω => W ω * Z ω) ≤ (PW P X Y).E fun ω =>
      W ω * (F.Phi r ms sn smp N ω + (t + 1) * cc V B K r) := by
  have a := Law.tc_split _ A W _ G ih
  have b := dlE (r := r) hV hD h x
  have c : ((PW P X Y).E fun ω => W ω * Z ω) ≤ (PW P X Y).E fun ω =>
      W ω * (ind (F.bad ω ms x) + G (A ω) ω) :=
    Law.E_mono _ fun ω => by
      by_cases hW : W ω = 0
      · simp [hW]
      refine mul_le_mul_of_nonneg_left ?_ (h.nn ω)
      by_cases hb : F.bad ω ms x
      · rw [ind_pos hb]; linarith [Z1 ω, G0 (A ω) ω]
      · rw [ind_neg hb, zero_add]; exact hZ ω hW hb
  simp only [Phi_insert, dl, mul_add, add_mul, one_mul, Law.E_add] at a b c ⊢
  linarith

omit [Nonempty M] in
lemma safe_read {ω : Wd P X Y} {ms sn smp} {ov : X → Option Y}
    (hs : ∀ x y, ov x = some y → F.Safe ω ms sn smp x y) (x) :
    F.Safe ω ms (insert x sn) smp x (over ov (F.idl ω ms) x) := by
  cases e : ov x with
  | some y0 =>
    simp only [over, e, Option.getD_some]
    exact (hs _ _ e).mono (subset_insert _ _) (List.Subset.refl _)
  | none =>
    simp only [over, e, Option.getD_none]
    exact (idl_cases ω ms x).imp id fun h1 => Or.inl ⟨mem_insert_self _ _, h1⟩

omit [Nonempty M] in
/-- The final verifier's reads are charged like queries. -/
lemma reads {α : Type} (hV : Balanced F.rV) (hD : Balanced F.rD) (ms : List M) (N : ℕ) (smp)
    (ov : X → Option Y) (t : Q X Y α) : ∀ (n : ℕ) sn (W : Wd P X Y → ℝ), t.Depth n → F.WI ms sn W →
    (∀ ω, W ω ≠ 0 → ∀ x y, ov x = some y → F.Safe ω ms sn smp x y) →
    ((PW P X Y).E fun ω => W ω * ind ((∃ x ∈ t.calls (over ov (F.prog ω)), F.bad ω ms x ∨
        1 ≤ F.psi r (ω .z) (hv ω) ms x (over ov (F.prog ω) x)) ∨ 1 ≤ F.Phi r ms sn smp N ω))
      ≤ (PW P X Y).E fun ω => W ω * (F.Phi r ms sn smp N ω + n * cc V B K r) := by
  induction t with
  | ret a =>
    intro n sn W _ h _
    refine Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left ?_ (h.nn ω)
    have a := Phi_nonneg (F := F) (r := r) (ms := ms) (sn := sn) (smp := smp) ω N
    have b : 0 ≤ (n : ℝ) * cc V B K r := mul_nonneg (by positivity) cc_nonneg
    simp only [Q.calls, List.not_mem_nil, false_and, exists_false, false_or, ind]
    split_ifs <;> linarith
  | ask x k ih =>
    intro n sn W hc h hs
    rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel hc.1).symm]
    refine call hV hD h x N _ (fun ω => over ov (F.idl ω ms) x) _
      (fun y ω => ind ((∃ x' ∈ (k y).calls (over ov (F.prog ω)), F.bad ω ms x' ∨
        1 ≤ F.psi r (ω .z) (hv ω) ms x' (over ov (F.prog ω) x')) ∨ 1 ≤ F.Phi r ms (insert x sn) smp N ω))
      (fun ω => ind_le_one _) (fun y ω => ind_nonneg _) (fun ω hW hb => ind_mono ?_) fun y => ?_
    · have e : over ov (F.idl ω ms) x = over ov (F.prog ω) x := by simp only [over, idl, if_neg hb]
      have s := (safe_read (hs ω hW) x).le (r := r) N
      rw [e] at s ⊢
      rintro (⟨x', h1, h2⟩ | h1)
      · rcases List.mem_cons.1 h1 with rfl | h1
        · exact Or.inr ((h2.resolve_left hb).trans s)
        · exact Or.inl ⟨x', h1, h2⟩
      · refine Or.inr (h1.trans ?_)
        rw [Phi_insert]
        exact le_add_of_nonneg_right (mul_nonneg (ind_nonneg _) (psi_nonneg ..))
    · exact ih y (n - 1) _ _ (hc.2 y)
        (h.mul (fun _ _ H => H.of_insert) _ (fun _ _ H => by
          simp only [over, H.idl (mem_insert_self _ _)]) y)
        fun ω hW x' y' H => (hs ω (left_ne_zero_of_mul hW) _ _ H).mono (subset_insert _ _) (List.Subset.refl _)

lemma late (hV : Balanced F.rV) (hD : Balanced F.rD) (hv' : (F.once → r ≤ 1) ∧ ∀ k m s, (F.sc.Ver k m s).Depth v)
    (ms : List M) (N : ℕ) (pk : PK) (a : LateR X Y M S) :
    ∀ (T : ℕ) sn smp (own : List (X × Y)) (ov : X → Option Y)
      (tb : Wd P X Y → List (X × Y)) (W : Wd P X Y → ℝ),
    a.Calls T → F.WI ms sn W → (∀ ω, W ω ≠ 0 → F.pkH (hv ω) = pk) →
    (∀ ω x y, (x, y) ∈ tb ω ↔ (x, y) ∈ own ∨ (lit ∧ F.HR ω ms x ∧ y = F.prog ω x)) →
    (∀ ω, W ω ≠ 0 → ∀ x y, (x, y) ∈ own ∨ ov x = some y → F.Safe ω ms sn smp x y) →
    ((PW P X Y).E fun ω => W ω * F.sc.wLG lit pk ms a (over ov (F.prog ω)) (tb ω))
      ≤ (PW P X Y).E fun ω => W ω * (F.Phi r ms sn smp N ω + ((T + v : ℕ) : ℝ) * cc V B K r) := by
  induction a with
  | giveup =>
    intro T sn smp own ov tb W _ h _ _ _
    exact Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left
      (add_nonneg (Phi_nonneg ω N) (mul_nonneg (by positivity) cc_nonneg)) (h.nn ω)
  | out m s =>
    intro T sn smp own ov tb W _ h hk _ hs
    refine le_trans (Law.E_mono _ fun ω => ?_) (reads hV hD ms N smp ov (F.sc.Ver pk m s) (T + v) sn W
      ((hv'.2 pk m s).mono (by omega)) h fun ω hW x y H => hs ω hW x y (Or.inr H))
    by_cases hW : W ω = 0
    · simp [hW]
    refine mul_le_mul_of_nonneg_left (ind_mono fun hw => ?_) (h.nn ω)
    by_contra hn
    push Not at hn
    rw [← hk ω hW] at hw hn
    have ho : ∀ i, (F.Dl (hv ω) i ms).length ≤ r := fun i => by_contra fun ho =>
      absurd (le_trans (le_trans (by rw [ovl, show r + 1 - (F.Dl (hv ω) i ms).length = 0 by omega]; simp)
        (single_le_sum (f := fun i => ovl r (1 / Fintype.card I) N (F.Dl (hv ω) i ms).length)
          (fun _ _ => ovl_nonneg (by positivity) _ _) (mem_univ i))) (Ov_le ω N)) (not_le.2 hn.2)
    obtain ⟨x, h1, i, h2, h3⟩ := F.forgery (ω .z) (hv ω) ms m s _ hw.1 (fun o m1 a1 m2 a2 e =>
      card_le_one.1 ((len_Dl (hv ω) _ ms).symm.trans_le ((ho _).trans (hv'.1 o))) m1 (by simp [a1, e]) m2
        (mem_filter.2 ⟨List.mem_toFinset.2 a2, rfl⟩)) hw.2 fun x hx =>
      ⟨fun H => by_contra fun c => (hn.1 x hx).1 ⟨H, c⟩, fun e H => by_contra fun c => by
        have := (hn.1 x hx).2
        simp only [psi, e] at this
        rw [ind_pos ⟨H, c⟩] at this
        exact lt_irrefl _ this⟩
    have h4 := (hn.1 x h1).2
    simp only [psi, h2, if_neg hw.1] at h4
    refine absurd (cov_one (ho i) fun g => ?_) (not_le.2 h4)
    obtain ⟨m', a1, a2, a3⟩ := h3 g
    exact ⟨_, a2 ▸ mem_Dl (hv ω) ms a1, a3⟩
  | query x k ih =>
    intro T sn smp own ov tb W hc h hk ht hs
    rw [cast_T hc.1]
    refine call hV hD h x N _ (fun ω => over ov (F.idl ω ms) x) _
      (fun y ω => F.sc.wLG lit pk ms (k y) (over ov (F.prog ω)) ((if lit then [(x, y)] else []) ++ tb ω))
      (fun ω => (Scheme.wLG_01 ..).2) (fun y ω => (Scheme.wLG_01 ..).1)
      (fun ω _ hb => by simp only [Scheme.wLG, over, idl, if_neg hb, le_refl]) fun y => ?_
    refine ih y (T - 1) _ smp ((if lit then [(x, y)] else []) ++ own) ov _ _ (hc.2 y)
      (h.mul (fun _ _ H => H.of_insert) _ (fun _ _ H => by
        simp only [over, H.idl (mem_insert_self _ _)]) y) (fun ω hW => hk ω (left_ne_zero_of_mul hW))
      (fun ω x' y' => by simp only [List.mem_append, ht, or_assoc]) fun ω hW x' y' H => ?_
    have hW1 := left_ne_zero_of_mul hW
    have hy : over ov (F.idl ω ms) x = y := by
      by_contra e; exact right_ne_zero_of_mul hW (ind_neg e)
    rw [List.mem_append, or_assoc] at H
    rcases H with H | H
    · have : x' = x ∧ y' = y := by split_ifs at H <;> simpa using H
      obtain ⟨rfl, rfl⟩ := this
      exact hy ▸ safe_read (fun _ _ e => hs ω hW1 _ _ (Or.inr e)) x'
    · exact (hs ω hW1 _ _ H).mono (subset_insert _ _) (List.Subset.refl _)
  | sample x k ih =>
    intro T sn smp own ov tb W hc h hk ht hs
    rw [cast_T hc.1]
    simp only [Scheme.wLG, ← Law.E_mul, over_upd]
    rw [Law.E_comm]
    refine le_trans (Law.E_mono _ fun y => ih y (T - 1) sn ((x, y) :: smp) ((x, y) :: own) _
      (fun ω => (x, y) :: tb ω) W (hc.2 y) h hk
      (fun ω x' y' => by simp only [List.mem_cons, ht, or_assoc]) fun ω hW x' y' H => ?_) ?_
    · by_cases e : (x', y') = (x, y)
      · exact Or.inr (Or.inr (e ▸ List.mem_cons_self))
      refine (hs ω hW _ _ (H.imp (fun H => by simpa [e] using H) fun H => ?_)).mono (Subset.refl _)
        (List.subset_cons_self _ _)
      by_cases e2 : x' = x
      · subst e2; simp_all
      · rwa [Function.update_of_ne e2] at H
    · rw [Law.E_comm]
      refine Law.E_mono _ fun ω => ?_
      rw [Law.E_mul]
      refine mul_le_mul_of_nonneg_left ?_ (h.nn ω)
      have a := psi_avg (r := r) hV hD (ω .z) (hv ω) ms x
      have b : (0 : ℝ) ≤ 1 / Fintype.card V := by positivity
      simp only [Phi, List.map_cons, List.sum_cons, Law.E_add, Law.E_const]
      rw [F.mu, add_mul, one_mul]
      have : cc V B K r = 1 / Fintype.card V + cv V B K r := rfl
      linarith
  | rewind x y k ih =>
    intro T sn smp own ov tb W hc h hk ht hs
    rw [cast_T hc.1]
    refine call hV hD h x N _ (fun ω => decide ((x, y) ∈ own ∨
        (lit ∧ ¬ F.bad ω ms x ∧ F.HR ω ms x ∧ y = F.prog ω x))) _
      (fun b ω => F.sc.wLG lit pk ms (k b)
        (over (if b = true then Function.update ov x (some y) else ov) (F.prog ω)) (tb ω))
      (fun ω => (Scheme.wLG_01 ..).2) (fun y ω => (Scheme.wLG_01 ..).1)
      (fun ω _ hb => le_of_eq ?_) fun b => ?_
    · have e : ((x, y) ∈ own ∨ (lit ∧ ¬ F.bad ω ms x ∧ F.HR ω ms x ∧ y = F.prog ω x))
          ↔ (x, y) ∈ tb ω := by rw [ht]; simp only [hb, not_false_iff, true_and]
      simp only [Scheme.wLG, over_upd]
      by_cases hm : (x, y) ∈ tb ω
      · rw [if_pos hm, decide_eq_true (e.2 hm), if_pos rfl]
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
  | coin Ω L k ih =>
    intro T sn smp own ov tb W hc h hk ht hs
    simp only [Scheme.wLG, ← Law.E_mul]
    rw [Law.E_comm]
    exact Law.E_le _ fun c => ih c T sn smp own ov tb W (hc c) h hk ht hs

lemma early (hV : Balanced F.rV) (hI : Balanced F.rI) (hD : Balanced F.rD)
    (hv' : (F.once → r ≤ 1) ∧ ∀ k m s, (F.sc.Ver k m s).Depth v) (pk : PK) (a : EarlyR X Y M S) :
    ∀ (N T : ℕ) ms sn (own : List (X × Y)) (tb : Wd P X Y → List (X × Y)) (W : Wd P X Y → ℝ),
    a.Calls N T → F.WI ms sn W → (∀ ω, W ω ≠ 0 → F.pkH (hv ω) = pk) →
    (∀ ω x y, (x, y) ∈ tb ω ↔ (x, y) ∈ own ∨ (lit ∧ F.HR ω ms x ∧ y = F.prog ω x)) →
    (∀ ω, W ω ≠ 0 → ∀ x y, (x, y) ∈ own → F.Safe ω ms sn [] x y) →
    ((PW P X Y).E fun ω => W ω * F.sc.wEG lit (F.skH (ω .z)) pk (F.prog ω) a ms (tb ω))
      ≤ (PW P X Y).E fun ω => W ω * (F.Phi r ms sn [] N ω + ((T + v : ℕ) : ℝ) * cc V B K r) := by
  induction a with
  | late a =>
    intro N T ms sn own tb W hc h hk ht hs
    exact late hV hD hv' ms N pk a T sn [] own (fun _ => none) tb W hc h hk ht fun ω hW x y H =>
      hs ω hW x y (by simpa using H)
  | query x k ih =>
    intro N T ms sn own tb W hc h hk ht hs
    rw [cast_T hc.1]
    refine call hV hD h x N _ (fun ω => F.idl ω ms x) _
      (fun y ω => F.sc.wEG lit (F.skH (ω .z)) pk (F.prog ω) (k y) ms
        ((if lit then [(x, y)] else []) ++ tb ω))
      (fun ω => (Scheme.wEG_01 ..).2) (fun y ω => (Scheme.wEG_01 ..).1)
      (fun ω _ hb => by simp only [Scheme.wEG, idl, if_neg hb, le_refl]) fun y => ?_
    refine ih y N (T - 1) ms _ ((if lit then [(x, y)] else []) ++ own) _ _ (hc.2 y)
      (h.mul (fun _ _ H => H.of_insert) _ (fun _ _ H => H.idl (mem_insert_self _ _)) y)
      (fun ω hW => hk ω (left_ne_zero_of_mul hW))
      (fun ω x' y' => by simp only [List.mem_append, ht, or_assoc]) fun ω hW x' y' H => ?_
    have hy : F.idl ω ms x = y := by
      by_contra e; exact right_ne_zero_of_mul hW (ind_neg e)
    rcases List.mem_append.1 H with H | H
    · have : x' = x ∧ y' = y := by split_ifs at H <;> simpa using H
      obtain ⟨rfl, rfl⟩ := this
      exact (idl_cases ω ms x').imp id fun h1 => Or.inl ⟨mem_insert_self _ _, hy ▸ h1⟩
    · exact (hs ω (left_ne_zero_of_mul hW) _ _ H).mono (subset_insert _ _) (List.Subset.refl _)
  | sign m k ih =>
    intro N T ms sn own tb W hc h hk ht hs
    simp only [Scheme.wEG, ← Law.E_mul, fun ω : Wd P X Y => F.sign_run (ω .z) (hv ω) (F.prog ω) m () (F.prog_cell ω)]
    rw [Law.E_comm]
    refine Law.E_le _ fun u => ?_
    have a := Law.tc_split (PW P X Y) (fun ω => F.sigH (hv ω) m) W _
      (fun s ω => F.sc.wEG lit (F.skH (ω .z)) pk (F.prog ω) (k s) (m :: ms)
        ((if lit then ((F.sc.Sign (F.skH (ω .z)) m ()).calls (F.prog ω)).map
          fun x => (x, F.prog ω x) else []) ++ tb ω)) fun s =>
      ih s (N - 1) T (m :: ms) sn own _ _ (hc.2 s)
        (h.mul (fun _ _ H => H.of_cons) _ (fun _ _ H => F.sig_sm _ _ _ _ List.mem_cons_self H.hv) s)
        (fun ω hW => hk ω (left_ne_zero_of_mul hW))
        (fun ω x y => by
          by_cases hl : lit
          · simp only [hl, if_true, List.mem_append, ht, HR, List.mem_map, Prod.mk.injEq, true_and,
              List.mem_cons, exists_eq_or_imp, F.sign_calls (ω .z) (hv ω) (F.prog ω) m () (F.prog_cell ω)]
            constructor
            · rintro (⟨z, h1, rfl, rfl⟩ | H | H)
              · exact Or.inr ⟨⟨h1.1, Or.inr (Or.inl h1.2)⟩, rfl⟩
              · exact Or.inl H
              · exact Or.inr ⟨⟨H.1.1, H.1.2.imp id Or.inr⟩, H.2⟩
            · rintro (H | ⟨⟨H0, H | H | H⟩, rfl⟩)
              · exact Or.inr (Or.inl H)
              · exact Or.inr (Or.inr ⟨⟨H0, Or.inl H⟩, rfl⟩)
              · exact Or.inl ⟨x, ⟨H0, H⟩, rfl, rfl⟩
              · exact Or.inr (Or.inr ⟨⟨H0, Or.inr H⟩, rfl⟩)
          · simp [hl, ht])
        fun ω hW x y H => (hs ω (left_ne_zero_of_mul hW) x y H).imp (fun H => ⟨H.1, H.2.mono m⟩) id
    refine a.trans ?_
    have b := signE (r := r) (smp := []) hI h m (N - 1)
    rw [Nat.sub_add_cancel hc.1] at b
    simp only [mul_add, Law.E_add]
    linarith
  | coin Ω L k ih =>
    intro N T ms sn own tb W hc h hk ht hs
    simp only [Scheme.wEG, ← Law.E_mul]
    rw [Law.E_comm]
    exact Law.E_le _ fun c => ih c N T ms sn own tb W (hc c) h hk ht hs

variable (F) in
theorem sound (hV : Balanced F.rV) (hI : Balanced F.rI) (hD : Balanced F.rD)
    (hv' : (F.once → r ≤ 1) ∧ ∀ k m s, (F.sc.Ver k m s).Depth v) (N T : ℕ) (lit : Prop)
    (A : PK → EarlyR X Y M S) (hA : ∀ pk, (A pk).Calls N T) :
    F.sc.advG lit A ≤ ((T + v : ℕ) : ℝ) * cc V B K r
      + Fintype.card I * (N.choose (r + 1) * (1 / (Fintype.card I : ℝ)) ^ (r + 1)) := by
  have e := F.reparam fun z f => F.sc.wEG lit (F.sc.sk z f) (F.sc.pk z f) f (A (F.sc.pk z f)) []
    (if lit then ((F.sc.Gen z).calls f).map fun x => (x, f x) else [])
  have e0 : F.sc.μ = fun _ => Law.unif Y := funext F.mu
  rw [Scheme.advG, Scheme.EW, F.coin0, e0]
  refine le_trans (le_of_eq e) ?_
  simp only [Scheme.sk, Scheme.pk, fun ω : Wd P X Y => F.gen_run (ω .z) (hv ω) (F.prog ω) (F.prog_cell ω)]
  have h1 : F.WI ([] : List M) ∅ fun _ => (1 : ℝ) := ⟨fun _ => zero_le_one, fun _ _ _ => rfl⟩
  have a := Law.tc_split (PW P X Y) (fun ω => F.pkH (hv ω)) (fun _ => 1) _
    (fun pk ω => F.sc.wEG lit (F.skH (ω .z)) pk (F.prog ω) (A pk) []
      (if lit then ((F.sc.Gen (ω .z)).calls (F.prog ω)).map fun x => (x, F.prog ω x) else [])) fun pk =>
    early (r := r) hV hI hD hv' pk (A pk) N T [] ∅ [] _ _ (hA pk)
      (h1.mul (fun _ _ H => H) _ (fun _ _ H => F.pk_sm _ _ _ H.hv) pk)
      (fun ω hW => by_contra fun c => right_ne_zero_of_mul hW (ind_neg c))
      (fun ω x y => by
        by_cases hl : lit
        · simp only [hl, if_true, HR, List.mem_map, Prod.mk.injEq, true_and, List.not_mem_nil,
            false_and, exists_false, or_false, false_or, F.gen_calls (ω .z) (hv ω) (F.prog ω) (F.prog_cell ω)]
          exact ⟨fun ⟨z, h1, h2, h3⟩ => h2 ▸ ⟨h1, h3.symm⟩, fun H => ⟨x, H.1, rfl, H.2.symm⟩⟩
        · simp [hl])
      fun ω _ x y H => by simp at H
  simp only [one_mul] at a
  refine a.trans (Law.E_le _ fun ω => le_of_eq ?_)
  simp [Phi, Ov, Dl, ovl]
  ring

variable (F) in
lemma forgeBound {qs : ℕ} {err : ℕ → ℝ}
    (h : ∀ T lit (A : PK → EarlyR X Y M S), (∀ pk, (A pk).Calls qs T) → F.sc.advG lit A ≤ err T) :
    ∀ T, (∀ A : PK → EarlyR X Y M S, (∀ pk, (A pk).Calls qs T) →
      F.sc.advT A ≤ err T ∧ F.sc.advR F.sc.verPay A ≤ err T) ∧
    ∀ A : PK → Early X Y M S, (∀ pk, (A pk).Calls qs T) → F.sc.adv A ≤ err T := fun T =>
  ⟨fun A hA => ⟨by rw [Scheme.advT_eq]; exact h _ _ A hA, by rw [Scheme.advR_eq]; exact h _ _ A hA⟩,
    fun A hA => by rw [Scheme.adv_eq]; exact h _ _ _ fun pk => ((A pk).toR_calls _ _).2 (hA pk)⟩
end Frame
end Graph
end PlainSigFloors
