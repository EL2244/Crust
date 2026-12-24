import Vrf.Hash.Audit.Proof.Reach
/-! Bias under a deadline. All outputs under one key are merged into one point. -/
noncomputable section
namespace Vrf.Hash.Audit.Timed
open Classical Common Vrf.Core Function
open scoped ENNReal
variable {X Y Acc B S In N Msg α : Type} {h : ℕ} (e : Points Acc B S In N Msg h ↪ X) (π : Y → N) (lift : S ↪ In) (join : N × N ↪ In)
  (W : Key Acc B N → List (Input h Msg × Y) → Prop) (χ : PMF B) (q₀ n : ℕ)
abbrev Long (Y S Msg : Type) (h : ℕ) := Y × (Input h Msg × S → Y)
def cls (x : X) : Option (Key Acc B N × Input h Msg × S) := if t : ∃ u, e (.inr u) = x then some t.choose else none
theorem cls_inr (u) : cls e (e (.inr u)) = some u := by
  have t : ∃ u', e (.inr u') = e (.inr u) := ⟨u, rfl⟩
  rw [cls, dif_pos t, Sum.inr.inj (e.injective t.choose_spec)]
theorem cls_inl (u) : cls e (e (.inl u)) = none := dif_neg fun ⟨_, t⟩ => by cases e.injective t
theorem names : Bias.Names (cls e) := fun x x' i a b => by
  have f {x} (a : cls e x = some i) : e (.inr i) = x := by
    unfold cls at a; split at a
    · rename_i t; cases a; exact t.choose_spec
    · cases a
  exact (f a).symm.trans (f b)
def far : (Acc × B) × Addr × In ⊕ Key Acc B N ↪ X ⊕ Key Acc B N := (Embedding.inl.trans e).sumMap (.refl _)
abbrev via (p : Prog X (fun _ => Y) α) : Prog (X ⊕ Key Acc B N) (fun _ => Long Y S Msg h) α := p.via (Bias.unmerge (cls e))
def simVia : Sim (Prog X fun _ => Y) (Prog (X ⊕ Key Acc B N) fun _ => Long Y S Msg h) where
  rel p p' := via e p = p'
  pure _ := rfl
  bind a b := by rw [← a, via, via_bind]; exact congrArg _ (funext b)
/-- The check on the merged oracle. -/
def check (pk : Key Acc B N) (i : Input h Msg) (w : S × List N) : Prog (X ⊕ Key Acc B N) (fun _ => Long Y S Msg h) (Option Y) := do
  if ← accepts (fun a x => (π ·.1) <$> call (R := fun _ => Long Y S Msg h) (tree (low (far e)) pk.1.2 pk.1.1 (a, x))) join h pk.2 i.1
    (lift w.1, w.2) then (fun v => some (v.2 (i, w.1))) <$> call (far e (.inr pk)) else pure none
theorem via_verify' (pk i w) : via e (verify e π lift join pk i w) = check e π lift join pk i w := by
  refine (simVia e).bind (sim_accepts (simVia e) (fun a x => ?_) ..) fun _ => (simVia e).ite ?_ rfl <;>
    simp [simVia, th, Bias.unmerge, Bias.merged, Bias.part, cls_inl, cls_inr] <;> rfl
variable {ν : PMF (Long Y S Msg h)}
theorem mem_each {Z V : Type} {ν : Z → PMF V} {n} (f : Fin n → Prog Z (fun _ => V) α) {T r} (hr : r ∈ (lawWith (ro ν) (each n f) T).support)
    (j) : ∃ T', ∃ u ∈ (lawWith (ro ν) (f j) T').support, u.1 = r.1 j ∧ Le u.2 r.2 := by
  induction n generalizing T with
  | zero => exact j.elim0
  | succ n ih =>
    obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
    cases mem_lawWith_pure.1 hr
    exact j.cases ⟨T, u, hu, rfl, run_le ν (r := w) _ hw⟩ fun j => ih (r := w) _ hw j
theorem calls_each' {Q : Type} {R : Q → Type} {n m} {f : Fin n → Prog Q R α} (hf : ∀ j, Law.Calls All (f j) m) :
    Law.Calls All (each n f) (n * m) := by
  induction n with
  | zero => trivial
  | succ n ih => exact Law.calls_mono (calls_seq (hf 0) fun _ => calls_seq (b := 0) (ih fun j => hf j.succ) fun _ => trivial) (by ring_nf; rfl)
theorem of_check [Nonempty Y] {pk i w T u y T'} (hu : u ∈ (lawWith (ro fun _ => ν) (check e π lift join pk i w) T).support) (t : u.1 = some y)
    (le : Le u.2 T') (s : ¬ Split join h (tab (far e) (π ·.1) pk T') pk.2) :
    ∃ v, T' (far e (.inr pk)) = some v ∧ Reach h join (tab (far e) (π ·.1) pk T') pk.2 i.1 (lift w.1) ∧ v.2 (i, w.1) = y := by
  obtain ⟨a, ha, hu⟩ := mem_lawWith_seq.1 hu
  split at hu
  · rename_i k
    obtain ⟨c, hc, rfl⟩ := mem_lawWith_map.1 hu
    obtain ⟨g, ag⟩ := agree_fill T'
    have := opens_of_accepts (fun _ => ν) (tree (low (far e)) pk.1.2 pk.1.1) (π ·.1) ha k (T' := T')
      (fun x v q => le x v (run_le _ (r := c) _ hc x v q)) ag
    refine ⟨c.1, le _ _ ?_, reach_of_opens (c := i.1) s this, Option.some.inj t⟩
    rw [lawWith_call] at hc
    show c.2 _ = _
    rw [(mem_ro _ hc).1]; simp
  · cases mem_lawWith_pure.1 hu; cases t
variable [Fintype Y] [Nonempty Y] [Fintype Msg] (μ ε : ℝ≥0∞)
abbrev St (Acc B N : Type) := Option B × Option (Acc → N) × ℕ
def pot : St Acc B N × Tb (X ⊕ Key Acc B N) (Long Y S Msg h) → ℝ≥0∞
  | ((none, _), T) => (Tab.dom T).ncard * μ + (rest q₀ μ 0 + q₀ * ε)
  | ((some b, none, m), T) => if m ≤ q₀ then before join (far e) (π ·.1) (·.2) lift W μ ε b q₀ m T else 0
  | ((some b, some r, m), T) => if m ≤ q₀ then after join (far e) (π ·.1) (·.2) lift W ε b r T else 0
abbrev G := game e π lift join (verify e π lift join) W χ q₀ n
omit [Fintype Y] [Nonempty Y] [Fintype Msg] in
theorem last_eq (V a l b r m) : (game e π lift join V W χ q₀ n).last (a, l) (some b, some r, m) =
    (fun L => m ≤ q₀ ∧ Bias.Holds (W ((a, b), r a)) L) <$> Bias.accepted ⟨_, _, Y, _, V⟩ (fun _ => some ((a, b), r a)) l := rfl
abbrev claims (pk : Key Acc B N) (l : Fin n → Input h Msg × S × List N) :=
  each n fun j => Option.map ((l j).1, ·) <$> check e π lift join pk (l j).1 (l j).2
omit [Fintype Y] [Nonempty Y] [Fintype Msg] in
theorem calls_claims (pk l) : Law.Calls All (claims e π lift join n pk l) (n * (h + 2)) := calls_each' fun j => Law.calls_map.2
  (calls_seq (a := h + 1) (b := 1) (calls_accepts (tree (low (far e)) pk.1.2 pk.1.1) _ ..) fun c => by
    cases c; exacts [trivial, Law.calls_map.2 (calls_call ..)])
omit [Fintype Y] [Fintype Msg] in
theorem won_of (hW : ∀ pk, ¬ W pk []) {pk l T y} (hy : y ∈ (lawWith (ro fun _ => ν) (claims e π lift join n pk l) T).support)
    (s : ¬ Split join h (tab (far e) (π ·.1) pk y.2) pk.2) : Bias.Holds (W pk) ((List.ofFn y.1).filterMap id) →
    Won join (far e) (π ·.1) (·.2) lift W y.2 pk := fun ⟨w, hw, sub⟩ => by
  have f z (hz : z ∈ w) : ∃ v x, y.2 (far e (.inr pk)) = some v ∧
      Reach h join (tab (far e) (π ·.1) pk y.2) pk.2 z.1.1 (lift x) ∧ v.2 (z.1, x) = z.2 := by
    obtain ⟨_, t, q⟩ := List.mem_filterMap.1 (sub hz)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 t
    obtain ⟨T', u, hu, c, le⟩ := mem_each _ hy j
    obtain ⟨u', hu', rfl⟩ := mem_lawWith_map.1 hu
    obtain ⟨y', t, rfl⟩ := Option.map_eq_some_iff.1 (c.trans q)
    exact let ⟨v, k⟩ := of_check e π lift join hu' t le s; ⟨v, _, k⟩
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil w fun d => hW _ (d ▸ hw)
  obtain ⟨v, -, t, -⟩ := f z hz
  refine ⟨v, t, w, hw, fun z hz => ?_⟩
  obtain ⟨v', x, t', k⟩ := f z hz
  cases t.symm.trans t'; exact ⟨x, k⟩
omit [Fintype Y] [Nonempty Y] [Fintype Msg] in
theorem via_last (a l b r m) : via e ((G e π lift join W χ q₀ n).last (a, l) (some b, some r, m)) =
    (fun v => m ≤ q₀ ∧ Bias.Holds (W (reg b r a)) ((List.ofFn v).filterMap id)) <$> claims e π lift join n (reg b r a) l := by
  simp only [last_eq, Bias.accepted, via, via_map, via_each, Option.elim, Functor.map_map, claims, ← via_verify']
variable {μ ε} [Nonempty S] (hh : h ≤ 31) (hμ : ∀ n, mean ν (fun y => ind (π y.1 = n)) ≤ μ) (hε : Rare (·.2) W ν ε) (hW : ∀ pk, ¬ W pk [])
include hh hμ hε hW
omit [Fintype Y] [Fintype Msg] in
theorem claims_le (a l b r T) : mean (lawWith (ro fun _ => ν) (claims e π lift join n (reg b r a) l) T)
    (fun y => ind (Bias.Holds (W (reg b r a)) ((List.ofFn y.1).filterMap id))) ≤
    after join (far e) (π ·.1) (·.2) lift W ε b r T + (n * (h + 2) : ℕ) * μ := by
  have hc := calls_claims e π lift join n (reg b r a) l
  have := mean_lawWith_le_calls (h := ro fun _ => ν) (o := All) (Ψ := after join (far e) (π ·.1) (·.2) lift W ε b r)
    (Inv := fun _ _ => True) (c := All) (δ := μ) (fun _ _ _ _ _ _ _ => trivial)
    (fun x T _ _ _ => (after_step b r hh hμ hε hW x T).trans_eq (by simp)) hc hc (s := T) trivial
  refine le_trans (mean_mono _ fun y hy => ?_) this
  have k : Bias.Holds (W (reg b r a)) ((List.ofFn y.1).filterMap id) → Lost join (far e) (π ·.1) (·.2) lift W b r y.2 :=
    fun t => ⟨a, or_iff_not_imp_left.2 fun s => won_of e π lift join W n hW hy s t⟩
  exact le_min (ind_le_one _) (le_trans (ind_mono k) le_self_add)
theorem last_le (a s T) : mean (lawWith (ro fun _ => ν) (via e ((G e π lift join W χ q₀ n).last a s)) T) (fun r => ind r.1) ≤
    pot e π lift join W q₀ μ ε (s, T) + (n * (h + 2) : ℕ) * μ := by
  obtain ⟨a, l⟩ := a
  obtain ⟨_ | b, _ | r, m⟩ := s
  iterate 3 exact (mean_pure ..).le.trans (ind_false.le.trans zero_le)
  rw [via_last, mean_lawWith_map]
  by_cases hn : m ≤ q₀
  · simp only [pot, hn, if_true, true_and]; exact claims_le e π lift join W n hh hμ hε hW ..
  · exact mean_le _ fun y _ => (ind_neg fun t => hn t.1).trans_le zero_le
omit hh hμ hε hW [Nonempty S] [Fintype Y] [Nonempty Y] [Fintype Msg]
abbrev host (x) (s : St Acc B N) := via (Msg := Msg) e ((G e π lift join W χ q₀ n).host x s)
theorem under_inl (x s T) : under (ro fun _ => ν) (host e π lift join W χ q₀ n) (.inl x) (s, T) =
    (ro (fun _ => ν) (Bias.merged (cls e) x) T).map fun y => (Bias.part (cls e) x y.1,
      (if s.1.isSome ∧ s.2.1.isNone then (s.1, s.2.1, s.2.2 + 1) else s : St Acc B N), y.2) := by
  refine (congrArg (fun p => (lawWith _ p T).map _) (via_map _ (call x) _)).trans ?_
  simp only [via_call, Bias.unmerge, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem under_beacon (s T) : under (ro fun _ => ν) (host e π lift join W χ q₀ n) (.inr .beacon) ((none, s), T) = χ.map fun b =>
    (b, (some b, s), T) := by
  refine (congrArg (fun p => (lawWith _ p T).map _) (via_map _ (sample χ) _)).trans ?_
  simp only [via_sample, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
abbrev Inv (u : St Acc B N × Tb (X ⊕ Key Acc B N) (Long Y S Msg h)) := (Tab.dom u.2).Finite ∧ (u.1.1 = none → u.1.2 = (none, 0))
theorem host_inv (x u) (i : Inv u) : ∀ r ∈ (under (ro fun _ => ν) (host e π lift join W χ q₀ n) x u).support, Inv r.2 := by
  obtain ⟨⟨ob, or, m⟩, T⟩ := u
  intro r hr
  rcases x with x | _ | r'
  · rw [under_inl] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨by rw [(mem_ro _ hy).1, Tab.dom_update]; exact i.1.insert _, by cases ob <;> cases or <;> simp_all [Inv]⟩
  · cases ob with
    | none => rw [under_beacon] at hr; obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨i.1, nofun⟩
    | some b => obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; cases mem_lawWith_pure.1 hw; exact i
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    cases mem_lawWith_pure.1 hw; exact ⟨i.1, by cases ob <;> cases or <;> simp_all [Inv]⟩
include hh hμ hε hW in
theorem host_le [Nonempty S] (hχ : ∀ b, χ b ≤ μ) (x u) (i : Inv u) :
    mean (under (ro fun _ => ν) (host e π lift join W χ q₀ n) x u) (fun r => pot e π lift join W q₀ μ ε r.2) ≤
      pot e π lift join W q₀ μ ε u + (x.isLeft).toNat * μ := by
  obtain ⟨⟨ob, or, m⟩, T⟩ := u
  rcases x with x | _ | r'
  · rw [under_inl, mean_map]
    simp only [Sum.isLeft_inl, Bool.toNat_true, Nat.cast_one, one_mul]
    rcases ob with _ | b
    · refine mean_le _ fun y hy => ?_
      simp only [pot, Option.isSome_none, Bool.false_eq_true, false_and, if_false, (mem_ro _ hy).1, Tab.dom_update]
      rw [add_right_comm, ← add_one_mul]; gcongr; exact_mod_cast Set.ncard_insert_le ..
    rcases or with _ | r
    · simp only [pot, Option.isSome_some, Option.isNone_none, and_self, if_true]
      by_cases hn : m + 1 ≤ q₀
      · simp only [hn, show m ≤ q₀ by omega, if_true]
        exact (before_step hh hμ hε hn _ T).trans le_self_add
      · simp [hn]
    · simp only [pot, Option.isNone_some, Bool.false_eq_true, and_false, if_false]
      split
      · exact after_step b r hh hμ hε hW _ T
      · simp
  · rcases ob with _ | b
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (i.2 rfl)
      rw [under_beacon, mean_map]
      simp only [pot, zero_le, if_true]
      exact (beacon_le hχ i.1).trans le_self_add
    · exact (mean_map ..).le.trans ((mean_pure ..).le.trans le_self_add)
  · refine (mean_map ..).le.trans ((mean_pure ..).le.trans (le_trans ?_ le_self_add))
    rcases ob with _ | b; · exact le_rfl
    rcases or with _ | r; swap; · exact le_rfl
    simp only [pot, Option.isSome_some, Option.isNone_none, and_self, if_true]
    split; exacts [close_le .., le_rfl]
theorem unbiased : Unbiased := fun X Y Acc B S In N Msg _ _ _ _ _ h e π lift join hh W χ q₀ n q ε μ A h1 hW hχ hY hA => by
  have h0 : 0 ≤ μ := ENNReal.toReal_nonneg.trans (hχ χ.support_nonempty.some)
  have hμ (n) : mean (unif (Long Y S Msg h)) (fun y => ind (π y.1 = n)) ≤ .ofReal μ := by
    have := le_of_spread hY n; rwa [← mean_ind_eq, mean_map, ← Bias.mean_fst (A := Input h Msg × S → Y)] at this
  have hε : Rare (·.2) W (unif (Long Y S Msg h)) (.ofReal ε) := fun pk s =>
    ((Bias.mean_snd (Y := Y) fun f : Input h Msg × S → Y => ind (Bias.Meets (W pk) fun i => f (i, s i.1))).trans (Bias.mean_comp (s := fun i : Input h Msg => (i, s i.1))
      (fun _ _ t => congrArg Prod.fst t) fun f => ind (Bias.Meets (W pk) f))).trans_le ((Bias.pr_le_iff h1).1 (hW pk).2)
  have hW pk := (hW pk).1
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [Env.law_random]
  refine (congrArg (fun p : PMF Prop => p True) (Bias.random_unmerge (Y := Y) (names e) ((G e π lift join W χ q₀ n).run A ()))).ge.trans ?_
  unfold Quantum.Textbook.random
  rw [lazy_eq_lawWith, ← mean_ind_true, mean_map]
  have : ((G e π lift join W χ q₀ n).run A ()).via (Bias.unmerge (cls e)) = (A ()).serve (host e π lift join W χ q₀ n) (none, none, 0) >>=
      fun r => via e ((G e π lift join W χ q₀ n).last r.1 r.2) :=
    (via_bind _ ((A ()).serve (G e π lift join W χ q₀ n).host (none, none, 0)) _).trans (congrArg (· >>= _) (via_serve ..))
  rw [this]
  refine (mean_lawWith_seq ..).le.trans ((mean_mono _ fun r _ => last_le e π lift join W χ q₀ n hh hμ hε hW r.1.1 r.1.2 r.2).trans ?_)
  rw [mean_add_const]
  refine (add_le_add_left ((mean_lawWith_serve ..).le.trans (mean_lawWith_le_calls (o := Sum.isLeft) (c := Sum.isLeft)
    (Ψ := pot e π lift join W q₀ (.ofReal μ) (.ofReal ε)) (Inv := fun _ => Inv) (fun x u _ _ i => host_inv e π lift join W χ q₀ n x u i)
    (fun x u _ _ i => host_le e π lift join W χ q₀ n hh hμ hε hW (le_of_spread hχ) x u i) hA hA ⟨by simp [Tab.dom], fun _ => rfl⟩)) _).trans ?_
  have s : ((∑ i ∈ Finset.Ico 0 q₀, i : ℕ) : ℝ) ≤ q₀ ^ 2 / 2 := by
    have := Finset.sum_range_id_mul_two q₀
    rw [← Finset.range_eq_Ico, le_div_iff₀ two_pos]
    exact_mod_cast this.le.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
  simp only [pot, Tab.dom, ne_eq, not_true_eq_false, Set.ofPred_false, Set.ncard_empty, Nat.cast_zero, zero_mul, zero_add, rest]
  simp (disch := positivity) only [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast at s ⊢; nlinarith
theorem unbiased192 : Unbiased192 := fun X Acc Msg _ e W n q ε A h1 hW hA => by
  refine (unbiased X Node Acc Node Half _ (Str 24) Msg 20 e (cut 24 ·) .inl .inr (by decide) W (unif Node) (2 ^ 80) n q ε (1 / 2 ^ 192) A h1 hW
    (spread_unif _ (by rw [card_str]; norm_num)) (spread_cut 24 8) hA).trans (le_of_eq ?_)
  push_cast; ring
end Vrf.Hash.Audit.Timed
