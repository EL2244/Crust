import Vrf.Ring.Proof.SharedPlay
import Vrf.Ring.Proof.SharedCounts
/-! # Part 4 and correctness in the shared games -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
theorem mean_not_injective (U : ℕ) (K : Type) [Fintype K] [Nonempty K] :
    mean (unif (Fin U → K)) (fun k => ind (¬ Injective k)) ≤ ENNReal.ofReal (U ^ 2 / Fintype.card K) := by
  refine (mean_ind_mono (E' := fun k => ∃ i ∈ Finset.univ, k i ∈ {v | ∃ j, j ≠ i ∧ k j = v}) _ fun k _ h => ?_).trans
    ((mean_ind_exists_le ..).trans ((Finset.sum_le_sum (g := fun _ => (U : ℝ≥0∞) / Fintype.card K) fun i _ => ?_).trans (le_of_eq ?_)))
  · obtain ⟨i, j, e, n⟩ := not_injective_iff.1 h; exact ⟨j, Finset.mem_univ _, i, n, e⟩
  · have := fresh_hit (S := ∅) (e := i) id (fun _ => Classical.arbitrary K) (fun g => {v | ∃ j, j ≠ i ∧ g j = v}) U
      (fun g => le_trans (Set.encard_le_encard fun v ⟨j, _, e'⟩ => (⟨j, trivial, e'⟩ : v ∈ g '' Set.univ))
        ((Set.encard_image_le ..).trans (by simp))) fun g v => by
      ext w; exact exists_congr fun j => and_congr_right fun n => by simp [n]
    simpa [show ∀ t g : Fin U → K, merge ∅ t g = g from fun _ _ => funext fun _ => if_neg id] using this
  · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]; simp [sq, mul_div_assoc]
namespace Scheme
variable {W : Ideal.World} {K X M V Y α β : Type} {S : Scheme W K X M V} (L : S.Listed) {U : ℕ} [Fintype K] [Nonempty K]
  (ω : W.Ω) (H : X × V → Y) (k : Fin U → K)
omit [Fintype K] [Nonempty K] in
theorem beside_out {σ : Type} (h : (c : W.Z ⊕ S.Z) → σ → PMF (Two W.R S.RZ c × σ)) (a : X × V) (T : σ) :
    lawWith (beside h H) (S.out a) T = .pure (H a, T) := lawWith_call ..
/-- The chance that the verifier accepts and `P` holds. -/
def passes (s : S.St) (π : S.Pf) (P : Prop) (T : Tab S.RZ) : ℝ≥0∞ :=
  mean (lawWith (Common.ro S.ν) (S.Γ.verify (s, (S.inst s).val ω) π) T) fun y => ind (y.1 = true ∧ P)
def stm (u : S.Sub) : S.St := ⟨(S.T.root u.ring).val ω, u.x, u.m, u.v⟩
theorem Listed.check_law (c : (L.vrf Y).Claim) (T) (φ) : mean (lawWith (beside (both (W.g ω) S.ν) H) ((L.vrf Y).check c) T) φ =
    (L.sub c).elim (φ (none, T)) fun u => mean (lawWith (Common.ro S.ν) (S.Γ.verify (stm ω u, (S.inst (stm ω u)).val ω) u.π) T)
      fun r => φ (if r.1 then some (H (u.x, u.v)) else none, r.2) := by
  obtain ⟨l, x, m, p⟩ := c
  simp only [Core.Ring.check, sub]
  rcases L.ring l with _ | g
  · exact mean_pure ..
  rcases p with _ | ⟨v, π⟩
  · exact mean_pure ..
  simp only [Option.bind_some, Option.map_some, Option.elim, mean_lawWith_seq, beside_up, both_calc, mean_pure, both_verify]
  refine congrArg _ (funext fun r => ?_)
  split
  · simp only [mean_lawWith_map, out, lawWith_call, beside, mean_pure]
  · exact mean_pure ..
/-- The judge of part 4. -/
def verdict : S.Forgery U → List S.St → Tab S.RZ → ℝ≥0∞
  | .ring g x m v π, l => passes ω ⟨(S.T.root g).val ω, x, m, v⟩ π
      (⟨(S.T.root g).val ω, x, m, v⟩ ∉ l ∧ ∀ a ∈ S.T.keys g, ∃ i, a = S.keys ω k i)
  | .frame s π i x', l => passes ω s π (s ∉ l ∧ H (s.x, s.v) = H (x', S.vals ω k (i, some x')))
variable [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y]
/-- The mean over all tables and keys. -/
def whole (φ : W.Ω → (X × V → Y) → (Fin U → K) → ℝ≥0∞) : ℝ≥0∞ :=
  mean W.μ fun ω => mean (unif (X × V → Y)) fun H => mean (unif (Fin U → K)) (φ ω H)
theorem judged_eq (B : S.Forger U Y) : S.real (S.judged B) = (whole fun ω H k =>
    mean (lawWith (beside (S.members ω k) H) ((B (S.keys ω k)).serve S.noting []) fun _ => none) fun r =>
      verdict ω H k r.1.1 r.1.2 r.2).toReal := by
  rw [real_eq, across, whole]; congr 2; funext ω
  rw [mean_comm]; congr 1; funext k
  show mean (lawWith (S.members ω k) _ _) _ = _
  rw [judged, mean_lawWith_seq, claimed_eq, aside_unif]; congr 1; funext H
  rw [claimBody, mean_lawWith_seq]; congr 1; funext ⟨⟨a, l⟩, T⟩
  cases a <;> simp only [mean_lawWith_seq, beside_up, members_base, both_calc, mean_pure, mean_lawWith_pure, both_verify, verdict,
    passes, lawWith_call, members_value, beside]
theorem Listed.chance_eq (win) (A : ((L.vrf Y).system U false).Player α) :
    ((L.vrf Y).system U false).chance (S.hashes Y) win A = (whole fun ω H k => mean (L.story ω H k A) fun r =>
      mean (lawWith (beside (both (W.g ω) S.ν) H) (win r.1 (S.keys ω k, k, r.2.1)) r.2.2) fun y => ind y.1).toReal := by
  rw [Core.System.chance, hashes_pr, whole]; congr 2; funext ω; congr 1; funext H
  exact L.play ω H A win _
theorem Listed.played_pr (A : ((L.vrf Y).system U false).Player α) (f : W.Ω → _ → Prog W.Z W.R Prop) :
    W.Pr (fun ω => L.played A >>= f ω) = (whole fun ω H k => mean (L.story ω H k A) fun r =>
      mean (fixed (W.g ω) (f ω (r.1, S.keys ω k, k, r.2.1))) ind).toReal := by
  rw [world_pr, whole]; congr 2; funext ω
  rw [fixed_seq, mean_bind, played, fixed_aside, mean_map, aside_unif]; congr 1; funext H
  refine (L.play ω H A _ _).trans ?_
  simp only [mean_lawWith_pure]
/-- The event of `twins`. -/
def Listed.Twins (l : List V) (log : ((L.vrf Y).system U false).Log) : Prop :=
  ∃ i l' x m b, (.prove i l' x m (), b) ∈ Core.System.acts log ∧ l' ≠ l ∧
    ∃ g ∈ L.ring l, ∃ g' ∈ L.ring l', (S.T.root g).val ω = (S.T.root g').val ω
theorem whole_ne {φ : W.Ω → (X × V → Y) → (Fin U → K) → ℝ≥0∞} (h : ∀ ω H k, φ ω H k ≤ 1) : whole φ ≠ ⊤ :=
  mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ (h _ _)
theorem whole_mono {φ ψ : W.Ω → (X × V → Y) → (Fin U → K) → ℝ≥0∞} (h : ∀ ω H k, φ ω H k ≤ ψ ω H k) : whole φ ≤ whole ψ :=
  mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => h ..
theorem whole_add (φ ψ : W.Ω → (X × V → Y) → (Fin U → K) → ℝ≥0∞) : (whole fun ω H k => φ ω H k + ψ ω H k) = whole φ + whole ψ := by
  simp only [whole, mean_add]
theorem Listed.twins_ge (A : ((L.vrf Y).system U false).Player α) (list : α → List V) :
    (whole fun ω H k => mean (L.story ω H k A) fun r => ind (L.Twins ω (list r.1) r.2.1)).toReal ≤ L.twins (L.twinR A list) := by
  simp only [twins, twinR, bind_map_left]
  rw [played_pr]
  refine ENNReal.toReal_mono (whole_ne fun _ _ _ => mean_le_one _ fun _ => mean_le_one _ ind_le_one)
    (whole_mono fun ω H k => mean_mono _ fun r _ => le_trans (ind_mono ?_) (mean_pure ..).ge)
  rintro ⟨i, l, x, m, b, h, e⟩
  exact ⟨l, List.mem_filterMap.2 ⟨_, h, rfl⟩, e⟩
theorem Listed.pair_ge (A : ((L.vrf Y).system U false).Player (Fin U × X × (L.vrf Y).Claim)) :
    (whole fun ω H k => mean (L.story ω H k A) fun r =>
      ind (∃ j, k j ≠ k r.1.1 ∧ S.vals ω k (j, some r.1.2.1) = S.vals ω k (r.1.1, some r.1.2.1))).toReal ≤ coll S.F (L.pairR A) := by
  have b (f : _ → Prog W.Z W.R Prop) : L.pairR A >>= f = L.played A >>= fun r =>
      (each U fun j => (S.F (r.2.2.1 j) (some r.1.2.1)).prog) >>= fun v => f (((List.finRange U).find? fun j =>
        r.2.2.1 j ≠ r.2.2.1 r.1.1 ∧ v j = v r.1.1).map fun j => (some r.1.2.1, r.2.2.1 j, r.2.2.1 r.1.1)) :=
    (Law.bind_assoc ..).trans (congrArg _ (funext fun r => Law.bind_assoc ..))
  simp only [coll, b]
  rw [played_pr]
  refine ENNReal.toReal_mono (whole_ne fun _ _ _ => mean_le_one _ fun _ => mean_le_one _ ind_le_one)
    (whole_mono fun ω H k => mean_mono _ fun r _ => ?_)
  have e : fixed (W.g ω) (each U fun j => (S.F (k j) (some r.1.2.1)).prog) = .pure fun j => S.vals ω k (j, some r.1.2.1) := by
    rw [fixed_still, lawWith_each (v := fun j => S.vals ω k (j, some r.1.2.1)) fun j => ?_, PMF.pure_map]
    rw [← via_self (S.F (k j) _).prog]; exact lawWith_calc (h := steady (W.g ω)) (fun _ _ => lawWith_call ..) _ _
  rw [fixed_seq, e, PMF.pure_bind]
  refine le_trans (ind_mono fun ⟨j, h⟩ => ?_) (mean_pure ..).ge
  rcases e : (List.finRange U).find? _ with _ | j'
  · simpa [h] using List.find?_eq_none.1 e j (List.mem_finRange j)
  · have := List.find?_some e
    have := of_decide_eq_true this
    exact ⟨_, _, _, rfl, this.1, this.2⟩
omit [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y] in
theorem passes_split {s : S.St} {π T} {P Q R : Prop} (h : P → Q ∨ R) : passes ω s π P T ≤ passes ω s π Q T + ind R := by
  rw [passes, passes, ← mean_add_const]
  exact mean_mono _ fun y _ => (ind_mono fun ⟨a, b⟩ => (h b).imp_left fun c => ⟨a, c⟩).trans (ind_or_le ..)
omit [Fintype K] [Nonempty K] [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y] in
theorem verdict_le (a : S.Forgery U) (l T) : verdict ω H k a l T ≤ 1 := by cases a <;> exact mean_ind_le_one ..
omit [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y] in
theorem Listed.sub_eq {c : (L.vrf Y).Claim} {u : S.Sub} (e : L.sub c = some u) : L.ring c.1 = some u.ring ∧ u.x = c.2.1 ∧ u.m = c.2.2.1 := by
  obtain ⟨g, h, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨h, rfl, rfl⟩
theorem Listed.forges_le (d : S.Forgery U) (A) : ((L.vrf Y).system U false).chance (S.hashes Y) (L.vrf Y).forges A ≤
    S.real (S.judged (L.toForger d A)) + L.twins (L.twinR A (·.1)) := by
  refine le_trans ?_ (add_le_add le_rfl (L.twins_ge A _))
  have n₁ := whole_ne (W := W) fun ω H k => mean_le_one (lawWith (beside (S.members ω k) H)
    ((L.toForger d A (S.keys ω k)).serve S.noting []) fun _ => none) fun r => verdict_le ω H k r.1.1 r.1.2 r.2
  have n₂ := whole_ne (W := W) fun ω H k => mean_ind_le_one (L.story ω H k A) fun r => L.Twins ω r.1.1 r.2.1
  rw [chance_eq, judged_eq, ← ENNReal.toReal_add n₁ n₂, ← whole_add]
  refine ENNReal.toReal_mono (by rw [whole_add]; exact ENNReal.add_ne_top.2 ⟨n₁, n₂⟩) (whole_mono fun ω H k => ?_)
  rw [toForger, serve_map, mean_lawWith_map, story_noted, ← mean_add]
  refine mean_mono _ fun r hr => ?_
  simp only [Core.Ring.forges, mean_lawWith_seq, mean_lawWith_pure]
  refine (L.check_law ..).le.trans ?_
  rcases e : L.sub r.1 with _ | u
  · simp [ind]
  obtain ⟨e₁, e₂, e₃⟩ := L.sub_eq e
  refine le_trans (mean_mono _ fun y _ => ind_mono fun h => ⟨by simpa using h.1, h.2⟩)
    (passes_split ω (s := stm ω u) (π := u.π) fun h => ?_)
  by_cases n : stm ω u ∈ L.noted ω k r.2.1
  · obtain ⟨i, l, g, h₁, h₂, h₃, -⟩ := L.story_served ω H k A r hr _ n
    exact .inr ⟨i, l, _, _, _, h₁, fun e => h.2 i () (e ▸ e₂ ▸ e₃ ▸ h₁), _, e₁, _, h₂, h₃⟩
  · exact .inl ⟨n, fun a ha => ((h.1 a ((L.keys _ _ e₁ a).1 ha)).1).imp fun _ => Eq.symm⟩
theorem Listed.clash_le (A : ((L.vrf Y).system U false).Player (Fin U × X × (L.vrf Y).Claim)) {q n : ℕ}
    (hq : ∀ pk, (A pk).Calls onOut q) (hn : ∀ pk, (A pk).Calls second n) :
    (whole fun ω H k => mean (L.story ω H k A) fun r => ind (∃ u ∈ L.sub r.1.2.2,
      (u.x, u.v) ≠ (r.1.2.1, S.vals ω k (r.1.1, some r.1.2.1)) ∧ H (u.x, u.v) = H (r.1.2.1, S.vals ω k (r.1.1, some r.1.2.1)))) ≤
    ENNReal.ofReal ((q + n + 2) ^ 2 / (2 * Fintype.card Y)) := by
  refine mean_le _ fun ω _ => (mean_comm ..).le.trans (mean_le _ fun k _ => ?_)
  have := whole_birthday (S.members ω k) ((fun c => let a := (c.2.1, S.vals ω k (c.1, some c.2.1))
    ((L.sub c.2.2).elim a fun u => (u.x, u.v), a)) <$> (A (S.keys ω k)).via (L.relay (S.keys ω k)))
    (L.relay_out (hq _) (hn _)).map fun _ => none
  push_cast at this
  refine le_trans (mean_mono _ fun H _ => ?_) this
  rw [mean_lawWith_map, story_via]
  exact mean_ind_mono _ fun r _ ⟨u, e, h⟩ => by rw [Option.mem_def.1 e]; exact h
theorem Listed.frames_le (d : S.Forgery U) (A) {q n : ℕ} (hq : ∀ pk, (A pk).Calls onOut q) (hn : ∀ pk, (A pk).Calls second n) :
    ((L.vrf Y).system U false).chance (S.hashes Y) (L.vrf Y).frames A ≤
    S.real (S.judged (L.toFramer d A)) + L.twins (L.twinR A (·.2.2.1)) + coll S.F (L.pairR A)
      + (q + n + 2) ^ 2 / (2 * Fintype.card Y) + U ^ 2 / Fintype.card K := by
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add (add_le_add le_rfl (L.twins_ge A _)) (L.pair_ge A)) le_rfl) le_rfl)
  have n₁ := whole_ne (W := W) fun ω H k => mean_le_one (lawWith (beside (S.members ω k) H)
    ((L.toFramer d A (S.keys ω k)).serve S.noting []) fun _ => none) fun r => verdict_le ω H k r.1.1 r.1.2 r.2
  have n₂ := whole_ne (W := W) fun ω H k => mean_ind_le_one (L.story ω H k A) fun r => L.Twins ω r.1.2.2.1 r.2.1
  have n₃ := whole_ne (W := W) fun ω H k => mean_ind_le_one (L.story ω H k A) fun r =>
    ∃ j, k j ≠ k r.1.1 ∧ S.vals ω k (j, some r.1.2.1) = S.vals ω k (r.1.1, some r.1.2.1)
  rw [chance_eq, judged_eq, ← ENNReal.toReal_add n₁ n₂, ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨n₁, n₂⟩) n₃, add_assoc]
  refine toReal_le_add_ofReal (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨n₁, n₂⟩, n₃⟩) (by positivity) ?_
  have inj : (whole (X := X) (V := V) (Y := Y) fun (_ : W.Ω) _ (k : Fin U → K) => ind (¬ Injective k)) ≤ _ :=
    mean_le _ fun _ _ => mean_le _ fun _ _ => mean_not_injective U K
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (L.clash_le A hq hn) inj))
  simp only [← whole_add]
  refine whole_mono fun ω H k => ?_
  rw [toFramer, serve_seq, mean_lawWith_seq, story_noted, ← mean_add_const _ _ (ind (¬ Injective k)), ← mean_add, ← mean_add, ← mean_add]
  refine mean_mono _ fun ⟨⟨i, x, c⟩, log, T⟩ hr => ?_
  simp only [Core.Ring.frames, mean_lawWith_seq, mean_lawWith_pure]
  refine (L.check_law ..).le.trans ?_
  simp only [beside_up, both_calc, beside_out, mean_pure]
  rcases e : L.sub c with _ | u
  · simp [ind]
  obtain ⟨e₁, e₂, e₃⟩ := L.sub_eq e
  have base' : lawWith (beside (S.members ω k) H) ((up (S.base (up (S.T.root u.ring).prog))).serve S.noting (L.noted ω k log)) T =
      .pure (((S.T.root u.ring).val ω, L.noted ω k log), T) := by
    rw [lawWith_serve, up, base, up, via_via, via_via]
    erw [lawWith_calc (ω := ω) (h := under (beside (S.members ω k) H) S.noting) (fun z u => by
      simp only [via_call, lawWith_call, under, noting, lawWith_map, beside, members_world, PMF.pure_map]), PMF.pure_map]
  simp only [Option.elim, serve_map, mean_lawWith_map, base', mean_pure, add_assoc]
  refine le_trans (mean_mono _ fun y _ => ((congrArg (mean · _) (beside_out H ..)).trans (mean_pure ..)).le.trans
    (ind_mono (p' := y.1 = true ∧ H (u.x, u.v) = H (x, S.vals ω k (i, some x)) ∧
    (x = c.2.1 → ∀ a, (.prove i c.1 c.2.1 c.2.2.1 a, true) ∉ Core.System.acts log)) fun h => ?_))
    ((passes_split ω (s := stm ω u) (π := u.π) fun h => ?_).trans (add_le_add le_rfl ((ind_or_le ..).trans (add_le_add le_rfl
      ((ind_or_le ..).trans (add_le_add le_rfl (ind_or_le ..)))))))
  · have ok : y.1 = true := by simpa using h.1
    exact ⟨ok, by simpa [ok, vals] using h.2.1, h.2.2.2⟩
  by_cases n : stm ω u ∈ L.noted ω k log
  swap; · exact .inl ⟨n, h.1⟩
  obtain ⟨j, l, g, h₁, h₂, h₃, h₄⟩ := L.story_served ω H k A _ hr _ n
  by_cases a : (u.x, u.v) = (x, S.vals ω k (i, some x))
  swap; · exact .inr (.inr (.inr (.inl ⟨u, rfl, a, h.1⟩)))
  obtain ⟨rfl, v⟩ := Prod.mk.inj a
  by_cases ji : j = i
  · subst ji
    exact .inr (.inl ⟨j, l, _, _, _, h₁, fun e => h.2 e₂ () (e ▸ e₂ ▸ e₃ ▸ h₁), _, e₁, _, h₂, h₃⟩)
  by_cases kk : k j = k i
  · exact .inr (.inr (.inr (.inr fun inj => ji (inj kk))))
  · exact .inr (.inr (.inl ⟨j, kk, h₄.symm.trans v⟩))
theorem Listed.gaps_le (d : S.Request U) (A) (fit : ∀ pk, Leaves (fun c => (L.ring c.2.1).isSome) (A pk)) :
    ((L.vrf Y).system U false).chance (S.hashes Y) (L.vrf Y).gaps A ≤ S.real (S.gapped (L.toRequest d A)) := by
  rw [chance_eq, Scheme.real_eq, whole, across]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..) (mean_mono _ fun ω _ => ?_)
  rw [mean_comm]; refine mean_mono _ fun k _ => ?_
  show _ ≤ mean (lawWith (S.members ω k) _ _) _
  rw [gapped, toRequest, mean_lawWith_seq, mean_lawWith_seq, toValues, aside_unif]
  refine mean_mono _ fun H _ => ?_
  rw [story_via]
  refine mean_mono _ fun ⟨⟨i, l, x, m, a⟩, log, T⟩ hr => ?_
  obtain ⟨g, e⟩ := Option.isSome_iff_exists.1 (lawWith_leaves (fit _) _ _ hr)
  by_cases h : S.keys ω k i ∈ l
  swap
  · simp only [Core.Ring.gaps, mean_lawWith_seq, mean_lawWith_pure, h, false_and, ind_neg id, mean_const]; exact zero_le
  have o := L.finds ω l g _ e h
  simp only [Core.Ring.gaps, mean_lawWith_seq, mean_pure, mean_lawWith_pure, mean_lawWith_map] at e ⊢
  simp only [e, Option.elim, mean_lawWith_seq, mean_lawWith_map, beside_up, members_base, both_calc, mean_pure, lawWith_call,
    members_prove, if_pos o, mean_map, prove, both_own, beside_out]
  refine mean_mono _ fun ⟨π, T'⟩ _ => ?_
  cases π
  · simp only [mean_lawWith_pure]; exact mean_ind_le_one .. |>.trans (ind_pos trivial).ge
  · simp only [Option.map_some, mean_lawWith_seq, mean_lawWith_map, beside_up, members_base, both_calc, mean_pure, both_verify]
    refine mean_mono _ fun y _ => ?_
    cases y.1
    · exact mean_ind_le_one .. |>.trans (ind_pos rfl).ge
    · simp [mean_lawWith_map, beside_out, ind, vals]
end Scheme
theorem sharedForge : SharedForge := fun W K X M V Y _ _ _ _ _ _ _ S L U d q n =>
  ⟨fun A hq hn => (L.forges_le d A).trans (add_le_add (unforgeable W K X M V Y S U _ (q + n) fun pk =>
      (L.relay_out (hq pk) (hn pk)).map) le_rfl),
    fun A hq hn => (L.frames_le d A hq hn).trans (by
      have := unforgeable W K X M V Y S U (L.toFramer d A) (q + n) fun pk =>
        L.framer_calls (r := 0) (L.relay_out (hq pk) (hn pk)) fun _ => .none _ _
      unfold Scheme.forgeErrors; linarith)⟩
theorem sharedCorrect : SharedCorrect := fun W K X M V _ _ _ _ _ _ _ S L U d A fit =>
  (L.gaps_le d A fit).trans (correct W K X M V S U _)
end Vrf.Ring
