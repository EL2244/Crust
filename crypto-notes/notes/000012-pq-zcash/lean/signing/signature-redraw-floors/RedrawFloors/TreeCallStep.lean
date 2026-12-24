import RedrawFloors.TreeEventSplit
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

section game
variable {X Y M R0 R SK PK S : Type}
def Late.toR : Late X Y M S → LateR X Y M S
  | .giveup => .giveup
  | .out m s => .out m s
  | .query x k => .query x fun y => (k y).toR
  | .sample x k => .sample x fun y => (k y).toR
  | @Late.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).toR
def Early.toR : Early X Y M S → EarlyR X Y M S
  | .late a => .late a.toR
  | .query x k => .query x fun y => (k y).toR
  | .sign m k => .sign m fun y => (k y).toR
  | @Early.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).toR
lemma Late.toR_calls (a : Late X Y M S) : ∀ T, a.toR.Calls T ↔ a.Calls T := by
  induction a <;> intro T <;> simp only [Late.toR, LateR.Calls, Late.Calls, *]
lemma Early.toR_calls (a : Early X Y M S) : ∀ N T, a.toR.Calls N T ↔ a.Calls N T := by
  induction a <;> intro N T <;> simp only [Early.toR, EarlyR.Calls, Early.Calls, Late.toR_calls, *]

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) (lit : Prop)
def wLG (pk : PK) (signed : List M) : LateR X Y M S → (X → Y) → List (X × Y) → ℝ
  | .giveup, _, _ => 0
  | .out m s, f, _ => ind (m ∉ signed ∧ (sc.Ver pk m s).run f = true)
  | .query x k, f, tab => wLG pk signed (k (f x)) f ((if lit then [(x, f x)] else []) ++ tab)
  | .sample x k, f, tab =>
      (sc.μ x).E fun y => wLG pk signed (k y) (Function.update f x y) ((x, y) :: tab)
  | .rewind x y k, f, tab =>
      if (x, y) ∈ tab then wLG pk signed (k true) (Function.update f x y) tab
      else wLG pk signed (k false) f tab
  | @LateR.coin _ _ _ _ _ _ L k, f, tab => L.E fun ω => wLG pk signed (k ω) f tab
def wEG (sk : SK) (pk : PK) (f : X → Y) : EarlyR X Y M S → List M → List (X × Y) → ℝ
  | .late a, signed, tab => sc.wLG lit pk signed a f tab
  | .query x k, signed, tab => wEG sk pk f (k (f x)) signed ((if lit then [(x, f x)] else []) ++ tab)
  | .sign m k, signed, tab =>
      sc.coin.E fun r => wEG sk pk f (k ((sc.Sign sk m r).run f)) (m :: signed)
        ((if lit then ((sc.Sign sk m r).calls f).map fun x => (x, f x) else []) ++ tab)
  | @EarlyR.coin _ _ _ _ _ _ L k, signed, tab => L.E fun ω => wEG sk pk f (k ω) signed tab
def advG (A : PK → EarlyR X Y M S) : ℝ :=
  sc.EW fun r0 f => sc.wEG lit (sc.sk r0 f) (sc.pk r0 f) f (A (sc.pk r0 f)) []
    (if lit then ((sc.Gen r0).calls f).map fun x => (x, f x) else [])

lemma wLG_01 (pk ms) (a : LateR X Y M S) : ∀ f tab,
    0 ≤ sc.wLG lit pk ms a f tab ∧ sc.wLG lit pk ms a f tab ≤ 1 := by
  induction a with
  | giveup => intro f t; simp [wLG]
  | out => intro f t; exact ⟨ind_nonneg _, ind_le_one _⟩
  | query x k ih => intro f t; exact ih _ _ _
  | sample x k ih => intro f t; exact ⟨Law.E_nonneg _ fun _ => (ih _ _ _).1, Law.E_le _ fun _ => (ih _ _ _).2⟩
  | rewind x y k ih => intro f t; simp only [wLG]; split_ifs <;> exact ih _ _ _
  | coin Ω L k ih => intro f t; exact ⟨Law.E_nonneg _ fun _ => (ih _ _ _).1, Law.E_le _ fun _ => (ih _ _ _).2⟩
lemma wEG_01 (sk pk f) (a : EarlyR X Y M S) : ∀ ms tab,
    0 ≤ sc.wEG lit sk pk f a ms tab ∧ sc.wEG lit sk pk f a ms tab ≤ 1 := by
  induction a with
  | late => intro f t; exact sc.wLG_01 ..
  | query x k ih => intro f t; exact ih _ _ _
  | sign x k ih => intro f t; exact ⟨Law.E_nonneg _ fun _ => (ih _ _ _).1, Law.E_le _ fun _ => (ih _ _ _).2⟩
  | coin Ω L k ih => intro f t; exact ⟨Law.E_nonneg _ fun _ => (ih _ _ _).1, Law.E_le _ fun _ => (ih _ _ _).2⟩

lemma advT_eq (A : PK → EarlyR X Y M S) : sc.advT A = sc.advG True A := by
  have l : ∀ pk ms (a : LateR X Y M S) f tab, sc.winLateT pk ms a f tab = sc.wLG True pk ms a f tab := by
    intro pk ms a
    induction a <;> intro f tab <;> simp only [winLateT, wLG, if_true, List.singleton_append, *]
  have e : ∀ sk pk f (a : EarlyR X Y M S) ms tab,
      sc.winEarlyT sk pk f a ms tab = sc.wEG True sk pk f a ms tab := by
    intro sk pk f a
    induction a <;> intro ms tab <;> simp only [winEarlyT, wEG, if_true, List.singleton_append, *]
  simp only [advT, advG, e, if_true]
lemma advR_eq (A : PK → EarlyR X Y M S) : sc.advR sc.verPay A = sc.advG False A := by
  have l : ∀ pk ms (a : LateR X Y M S) f tab,
      sc.winLateR (sc.verPay pk) ms a f tab = sc.wLG False pk ms a f tab := by
    intro pk ms a
    induction a <;> intro f tab <;> simp only [winLateR, wLG, if_false, List.nil_append, *]
    split_ifs with h <;> simp [verPay, h, ind]
  have e : ∀ sk pk f (a : EarlyR X Y M S) ms,
      sc.winEarlyR (sc.verPay pk) sk f a ms = sc.wEG False sk pk f a ms [] := by
    intro sk pk f a
    induction a <;> intro ms <;> simp only [winEarlyR, wEG, if_false, List.nil_append, *]
  simp only [advR, advG, e, if_false]
lemma adv_eq (A : PK → Early X Y M S) : sc.adv A = sc.advG False fun k => (A k).toR := by
  have l : ∀ pk ms (a : Late X Y M S) f tab,
      sc.wLG False pk ms a.toR f tab = sc.winLate pk ms a f := by
    intro pk ms a
    induction a <;> intro f tab <;> simp only [winLate, wLG, Late.toR, *]
  have e : ∀ sk pk f (a : Early X Y M S) ms tab,
      sc.wEG False sk pk f a.toR ms tab = sc.winEarly sk pk f a ms := by
    intro sk pk f a
    induction a <;> intro ms tab <;> simp only [winEarly, wEG, Early.toR, *]
  simp only [adv, advG, e]
end Scheme
end game

namespace Tree
variable {L : ℕ} {B K Y M : Type} [Fintype B] [Fintype K] [Fintype Y] [Nonempty Y] [Fintype M]
  [Nonempty M] {rI : Y → Fin L → B} {rD : Y → K → B} {r : ℕ} {lit : Prop}

lemma over_upd {X : Type} (c : X → Option Y) (f : X → Y) (x y) :
    Function.update (over c f) x y = over (Function.update c x (some y)) f := by
  funext z
  by_cases h : z = x
  · subst h; simp [over]
  · simp [over, h]

lemma Safe.mono {ω : Wd L B K Y M} {ms sn sn' smp smp' x y} (h : Safe ω ms sn smp x y) (h1 : sn ⊆ sn')
    (h2 : smp ⊆ smp') : Safe ω ms sn' smp' x y :=
  h.imp id (Or.imp (fun H => ⟨h1 H.1, H.2⟩) fun H => h2 H)

lemma cc_nonneg : 0 ≤ cc B K Y r := by unfold cc; positivity

/-- One call at x: pay for a bad address and for a new background value, then split by the answer. -/
lemma call {β : Type} (hD : Balanced rD) (hr : 1 ≤ r) {ms sn smp} {W : Wd L B K Y M → ℝ}
    (h : WI rI rD ms sn W) (x) (N : ℕ) (t : ℝ) (F : Wd L B K Y M → β) (V : Wd L B K Y M → ℝ)
    (G : β → Wd L B K Y M → ℝ) (V1 : ∀ ω, V ω ≤ 1) (G0 : ∀ b ω, 0 ≤ G b ω)
    (hV : ∀ ω, ¬ badA rI rD ω ms x → V ω = G (F ω) ω)
    (ih : ∀ b, ((PW L B K Y M).E fun ω => W ω * ind (F ω = b) * G b ω) ≤ (PW L B K Y M).E fun ω =>
      W ω * ind (F ω = b) * (Phi rI rD r ms (insert x sn) smp N ω + t * cc B K Y r)) :
    ((PW L B K Y M).E fun ω => W ω * V ω) ≤ (PW L B K Y M).E fun ω =>
      W ω * (Phi rI rD r ms sn smp N ω + (t + 1) * cc B K Y r) := by
  have a := Law.tc_split _ F W _ G ih
  have b := dlE hD hr h x
  have c : ((PW L B K Y M).E fun ω => W ω * V ω) ≤ (PW L B K Y M).E fun ω =>
      W ω * (ind (badA rI rD ω ms x) + G (F ω) ω) :=
    Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left (by
      by_cases hb : badA rI rD ω ms x
      · rw [ind_pos hb]; linarith [V1 ω, G0 (F ω) ω]
      · rw [ind_neg hb, hV ω hb, zero_add]) (h.nn ω)
  simp only [Phi_insert, dl, mul_add, add_mul, one_mul, Law.E_add] at a b c ⊢
  linarith

lemma cast_T {T v : ℕ} (h : 1 ≤ T) : ((T + v : ℕ) : ℝ) = ((T - 1 + v : ℕ) : ℝ) + 1 := by
  exact_mod_cast (by omega : T + v = T - 1 + v + 1)

lemma late (hL : 0 < L) (hD : Balanced rD) (hr : 1 ≤ r) (ms : List M) (N : ℕ)
    (a : LateR (Addr L B K Y M) Y M (Sig L B K Y)) :
    ∀ (T : ℕ) sn smp (own : List (Addr L B K Y M × Y)) (ov : Addr L B K Y M → Option Y)
      (tb : Wd L B K Y M → List (Addr L B K Y M × Y)) (W : Wd L B K Y M → ℝ),
    a.Calls T → WI rI rD ms sn W →
    (∀ ω x y, (x, y) ∈ tb ω ↔ (x, y) ∈ own ∨ (lit ∧ HR rI rD ω ms x ∧ y = prog rI ω x)) →
    (∀ ω, W ω ≠ 0 → ∀ x y, (x, y) ∈ own ∨ ov x = some y → Safe ω ms sn smp x y) →
    ((PW L B K Y M).E fun ω => W ω * (TREE M rI rD).wLG lit (pkH ω fun _ => none) ms a
        (over ov (prog rI ω)) (tb ω))
      ≤ (PW L B K Y M).E fun ω => W ω * (Phi rI rD r ms sn smp N ω
        + ((T + L * (Fintype.card K + 1) : ℕ) : ℝ) * cc B K Y r) := by
  induction a with
  | giveup =>
    intro T sn smp own ov tb W _ h _ _
    exact Law.E_mono _ fun ω => mul_le_mul_of_nonneg_left
      (add_nonneg (Phi_nonneg ω N) (mul_nonneg (by positivity) cc_nonneg)) (h.nn ω)
  | out m s =>
    intro T sn smp own ov tb W _ h _ hs
    calc _ ≤ (PW L B K Y M).E fun ω => W ω * (Phi rI rD r ms sn smp N ω
            + ∑ a, dl rI rD r ms sn (vcell m s a) ω) := by
          refine Law.E_mono _ fun ω => ?_
          by_cases hW : W ω = 0
          · simp [hW]
          refine mul_le_mul_of_nonneg_left ?_ (h.nn ω)
          have p0 := Phi_nonneg (rI := rI) (rD := rD) (r := r) (ms := ms) (sn := sn) (smp := smp) ω N
          have d0 : ∀ a, dl rI rD r ms sn (vcell m s a) ω ≤ ∑ a, dl rI rD r ms sn (vcell m s a) ω :=
            fun a => single_le_sum (f := fun a => dl rI rD r ms sn (vcell m s a) ω)
              (fun _ _ => dl_nonneg _ _) (mem_univ a)
          have d1 : 0 ≤ ∑ a, dl rI rD r ms sn (vcell m s a) ω := sum_nonneg fun _ _ => dl_nonneg _ _
          simp only [Scheme.wLG, ind]
          split_ifs with hw
          swap
          · linarith
          by_cases hb : ∃ a, badA rI rD ω ms (vcell m s a)
          · obtain ⟨a, ha⟩ := hb
            have := d0 a
            rw [dl, ind_pos ha] at this
            linarith [mul_nonneg (ind_nonneg (vcell m s a ∉ sn))
              (psi_nonneg (rI := rI) (rD := rD) (r := r) ω ms (vcell m s a) (ω (.g (vcell m s a))))]
          push Not at hb
          by_cases ho : (Dl rI ω s.idx ms).length ≤ r
          · obtain ⟨a, ha⟩ := forgery hL ω ms m s _ hw.1 hw.2 hb ho
            cases e : ov (vcell m s a) with
            | some y =>
              have := (hs ω hW _ y (Or.inr e)).le (rI := rI) (rD := rD) (r := r) N
              simp only [over, e, Option.getD_some] at ha
              linarith
            | none =>
              simp only [over, e, Option.getD_none] at ha
              rcases idl_cases (rI := rI) (rD := rD) ω ms (vcell m s a) with h1 | h1
              · rw [h1.psi] at ha; linarith
              · rw [idl, if_neg (hb a)] at h1
                rw [h1] at ha
                by_cases hx : vcell m s a ∈ sn
                · have := Safe.le (rI := rI) (rD := rD) (r := r) (ω := ω) (ms := ms) (smp := smp)
                    (Or.inr (Or.inl ⟨hx, rfl⟩)) N
                  linarith
                · have := d0 a
                  rw [dl, ind_neg (hb a), ind_pos hx] at this
                  linarith
          · have : 1 ≤ Ov rI r ω ms N := le_trans (by
              rw [ovl, show r + 1 - (Dl rI ω s.idx ms).length = 0 by omega]; simp)
              (single_le_sum (f := fun idx => ovl r (1 / Fintype.card (Fin L → B)) N
                (Dl rI ω idx ms).length) (fun _ _ => ovl_nonneg (by positivity) _ _) (mem_univ s.idx))
            have a := s1_nonneg (rI := rI) (rD := rD) (r := r) (ms := ms) (sn := sn) ω
            have b := s2_nonneg (rI := rI) (rD := rD) (r := r) (ms := ms) (smp := smp) ω
            unfold Phi; linarith
      _ ≤ _ := by
          simp only [mul_add, Law.E_add, mul_sum, Law.E_sum]
          refine add_le_add le_rfl ((sum_le_sum fun a _ => dlE hD hr h _).trans ?_)
          rw [sum_const, nsmul_eq_mul, ← Law.E_mul]
          refine Law.E_mono _ fun ω => ?_
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ cc_nonneg) (h.nn ω)
          refine Nat.cast_le.2 ?_
          simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, mul_add]
          omega
  | query x k ih =>
    intro T sn smp own ov tb W hc h ht hs
    rw [cast_T hc.1]
    refine call hD hr h x N _ (fun ω => over ov (idl rI rD ω ms) x) _
      (fun y ω => (TREE M rI rD).wLG lit (pkH ω fun _ => none) ms (k y) (over ov (prog rI ω))
        ((if lit then [(x, y)] else []) ++ tb ω))
      (fun ω => (Scheme.wLG_01 ..).2) (fun y ω => (Scheme.wLG_01 ..).1)
      (fun ω hb => by simp only [Scheme.wLG, over, idl, if_neg hb]) fun y => ?_
    refine ih y (T - 1) _ smp ((if lit then [(x, y)] else []) ++ own) ov _ _ (hc.2 y)
      (h.mul (fun _ _ H => H.of_insert) _ (fun _ _ H => by
        simp only [over, H.idl (mem_insert_self _ _)]) y)
      (fun ω x' y' => by simp only [List.mem_append, ht, or_assoc]) fun ω hW x' y' H => ?_
    have hW1 := left_ne_zero_of_mul hW
    have hy : over ov (idl rI rD ω ms) x = y := by
      by_contra e; exact right_ne_zero_of_mul hW (ind_neg e)
    rw [List.mem_append, or_assoc] at H
    rcases H with H | H
    · have : x' = x ∧ y' = y := by split_ifs at H <;> simpa using H
      obtain ⟨rfl, rfl⟩ := this
      cases e : ov x' with
      | some y0 =>
        simp only [over, e, Option.getD_some] at hy
        exact (hs ω hW1 _ _ (Or.inr (hy ▸ e))).mono (subset_insert _ _) (List.Subset.refl _)
      | none =>
        simp only [over, e, Option.getD_none] at hy
        exact (idl_cases (rI := rI) (rD := rD) ω ms x').imp id fun h1 =>
          Or.inl ⟨mem_insert_self _ _, hy ▸ h1⟩
    · exact (hs ω hW1 _ _ H).mono (subset_insert _ _) (List.Subset.refl _)
  | sample x k ih =>
    intro T sn smp own ov tb W hc h ht hs
    rw [cast_T hc.1]
    simp only [Scheme.wLG, ← Law.E_mul, over_upd]
    rw [Law.E_comm]
    refine le_trans (Law.E_mono _ fun y => ih y (T - 1) sn ((x, y) :: smp) ((x, y) :: own) _
      (fun ω => (x, y) :: tb ω) W (hc.2 y) h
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
      have a := psi_avg (rI := rI) hD hr ω ms x
      have b : (1 : ℝ) / Fintype.card Y ≤ 2 / Fintype.card Y := by gcongr; norm_num
      simp only [Phi, List.map_cons, List.sum_cons, Law.E_add, Law.E_const]
      have e : (TREE M rI rD).μ x = Law.unif Y := rfl
      rw [e, add_mul, one_mul]
      have : cc B K Y r = 2 / Fintype.card Y + (r / Fintype.card B : ℝ) ^ Fintype.card K := rfl
      linarith
  | rewind x y k ih =>
    intro T sn smp own ov tb W hc h ht hs
    rw [cast_T hc.1]
    refine call hD hr h x N _ (fun ω => decide ((x, y) ∈ own ∨
        (lit ∧ ¬ badA rI rD ω ms x ∧ HR rI rD ω ms x ∧ y = prog rI ω x))) _
      (fun b ω => (TREE M rI rD).wLG lit (pkH ω fun _ => none) ms (k b)
        (over (if b = true then Function.update ov x (some y) else ov) (prog rI ω)) (tb ω))
      (fun ω => (Scheme.wLG_01 ..).2) (fun y ω => (Scheme.wLG_01 ..).1)
      (fun ω hb => ?_) fun b => ?_
    · have e : ((x, y) ∈ own ∨ (lit ∧ ¬ badA rI rD ω ms x ∧ HR rI rD ω ms x ∧ y = prog rI ω x))
          ↔ (x, y) ∈ tb ω := by rw [ht]; simp only [hb, not_false_iff, true_and]
      simp only [Scheme.wLG, over_upd]
      by_cases hm : (x, y) ∈ tb ω
      · rw [if_pos hm, decide_eq_true (e.2 hm), if_pos rfl]
      · rw [if_neg hm, decide_eq_false (mt e.1 hm), if_neg Bool.false_ne_true]
    refine ih b (T - 1) _ smp own _ tb _ (hc.2 b)
      (h.mul (fun _ _ H => H.of_insert) _ (fun _ _ H => by
        rw [decide_eq_decide]
        exact or_congr Iff.rfl (and_congr Iff.rfl ⟨H.symm.HR, H.HR⟩)) b) ht fun ω hW x' y' H => ?_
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
      · exact Or.inl hy.2.2.1.hon
    · rw [Function.update_of_ne e2] at H; exact hs ω hW1 _ _ (Or.inr H)
  | coin Ω P k ih =>
    intro T sn smp own ov tb W hc h ht hs
    simp only [Scheme.wLG, ← Law.E_mul]
    rw [Law.E_comm]
    exact Law.E_le _ fun c => ih c T sn smp own ov tb W (hc c) h ht hs
end Tree
end PlainSigFloors
