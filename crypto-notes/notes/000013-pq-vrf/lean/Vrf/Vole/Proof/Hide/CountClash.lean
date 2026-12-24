import Vrf.Vole.Proof.Hide.CountFake
/-! # The last digest of a simulated proof is new -/
noncomputable section
namespace Vrf.Vole
open Classical Common Fintype Gadget Shape Function
open scoped ENNReal

section General
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {T₀ T : Tab V} {D : Z → Prop} {φ : β × Tab V → ℝ≥0∞} {c : ℝ≥0∞}
/-- T holds what T₀ holds on D. -/
def Agree (D : Z → Prop) (T₀ T : Tab V) : Prop := ∀ z, D z → T z = T₀ z
theorem pass_le {P : α → Prop} {p : Prog Z V α} {k : α → Prog Z V β} (hp : Only (¬ D ·) p) (hl : Leaves P p) (h : Agree D T₀ T)
    (hk : ∀ a T', P a → Agree D T₀ T' → mean (lawWith (ro ν) (k a) T') φ ≤ c) : mean (lawWith (ro ν) (p >>= k) T) φ ≤ c := by
  rw [mean_lawWith_seq]
  exact mean_le _ fun r hr => hk _ _ (lawWith_leaves hl _ r hr) fun z hz => (hp.keeps ν hr (not_not.2 hz)).trans (h z hz)
/-- A call at a new point gives a value in B with chance δ at most. -/
theorem hop_le {D' : Z → Prop} {z : Z} {k : V z → Prog Z V β} {B : Set (V z)} {δ : ℝ≥0∞} (hz : D z) (h : Agree D T₀ T)
    (hD : ∀ y, D' y → D y ∧ y ≠ z) (hB : mean (ν z) (fun v => ind (v ∈ B)) ≤ δ)
    (hk : ∀ v T', Agree D' T₀ T' → mean (lawWith (ro ν) (k v) T') φ ≤ ind (v ∈ B) + c) :
    mean (lawWith (ro ν) (call z >>= k) T) φ ≤ ind (T₀ z ≠ none) + (δ + c) := by
  rw [mean_lawWith_call_seq]
  refine (mean_mono _ fun r hr => hk r.1 r.2 fun y hy => ?_).trans ?_
  · rw [(mem_ro ν hr).1, update_of_ne (hD y hy).2, h y (hD y hy).1]
  rw [mean_add_const, ← add_assoc, ← h z hz]
  gcongr
  rcases e : T z with _ | v
  · rw [ro_none ν e, mean_map]; exact hB.trans le_add_self
  · exact (mean_ind_le_one ..).trans ((ind_pos (by simp)).ge.trans le_self_add)
/-- The values that key gives on the points of a table. -/
theorem keyed_card {Y : Type} (key : Z → Option Y) {N : ℕ} (hT : Tab.size T₀ ≤ N) :
    {y | ∃ z, T₀ z ≠ none ∧ key z = some y}.encard ≤ N := by
  rcases isEmpty_or_nonempty Y with _ | ⟨⟨y₀⟩⟩
  · simp [Set.eq_empty_of_isEmpty]
  refine le_trans (Set.encard_le_encard (t := (fun z => (key z).getD y₀) '' Tab.dom T₀) ?_) ((Set.encard_image_le ..).trans hT)
  rintro y ⟨z, hz, e⟩
  exact ⟨z, hz, by simp [e]⟩
theorem unif_small {Y : Type} {i : Fintype Y} {i' : Fintype Y} [j : Nonempty Y] {B : Set Y} {N : ℕ} {ε : ℝ≥0∞} (hB : B.encard ≤ N)
    (hε : (@card Y i : ℝ≥0∞)⁻¹ ≤ ε) : mean (@unif Y i' j) (fun y => ind (y ∈ B)) ≤ N * ε := by
  obtain rfl := Subsingleton.elim i i'
  exact mean_ind_mem_le _ (fun y => (unif_apply y).trans_le hε) B N hB
end General

variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}
/-- The digests that are still to be called: all (k = more + 2), after the first, and with k further rounds left. -/
def Pt.due (k : ℕ) : Pt R X → Prop
  | .first .. => R.more + 2 ≤ k | .second .. => R.more + 1 ≤ k | .next j .. => j.val < k | .third .. => True | _ => False
/-- The digest that the next hash extends. -/
def Pt.from (k : ℕ) : Pt R X → Option X.D
  | .second h .. => if k = R.more + 1 then some h else none
  | .next j h _ => if j.val + 1 = k then some h else none
  | .third h .. => if k = 0 then some h else none
  | _ => none
section Chain
variable {β : Type} {T₀ : Tab (Pt.Ans (R := R) (X := X))} {N : ℕ} {ε c : ℝ≥0∞} {φ : β × Tab (Pt.Ans (R := R) (X := X)) → ℝ≥0∞}
  (hT : Tab.size T₀ ≤ N) (hε : (card X.D : ℝ≥0∞)⁻¹ ≤ ε)
def used (T₀ : Tab (Pt.Ans (R := R) (X := X))) (k : ℕ) : Set X.D := {h | ∃ z, T₀ z ≠ none ∧ z.from k = some h}
include hT hε in
theorem used_le (k : ℕ) {i} : mean (@unif X.D i _) (fun h => ind (h ∈ used T₀ k)) ≤ N * ε := unif_small (keyed_card _ hT) hε
/-- The used digests, and at the last level also those in B. -/
def level (T₀ : Tab (Pt.Ans (R := R) (X := X))) (B : Set X.D) (k : ℕ) : Set X.D := {h | h ∈ used T₀ k ∨ k = 0 ∧ h ∈ B}
variable {B' : Set X.D} {e : ℝ≥0∞} (hB' : mean (unif X.D) (fun h => ind (h ∈ B')) ≤ e)
include hT hε hB'
theorem level_le (k : ℕ) {i} : mean (@unif X.D i _) (fun h => ind (h ∈ level T₀ B' k)) ≤ N * ε + if k = 0 then e else 0 := by
  obtain rfl := Subsingleton.elim i X.finD
  refine (mean_ind_or_le ..).trans (add_le_add (used_le hT hε k) ?_)
  split
  · exact (mean_ind_mono _ fun _ _ => And.right).trans hB'
  · exact mean_le _ fun _ _ => (ind_neg fun h => ‹¬ _› h.1).le
theorem rounds_le (say : List R.Ch → R.Msg) {K : X.D × List (R.Ch × R.Msg) → Run X R β}
    (hK : ∀ y T, Agree (Pt.due 0) T₀ T → mean (lawWith (ro Pt.law) (K y) T) φ ≤ ind (y.1 ∈ level T₀ B' 0) + c)
    (k : ℕ) (hk : k ≤ R.more) (h l T) (a : Agree (Pt.due k) T₀ T) :
    mean (lawWith (ro Pt.law) ((digests R X).rounds k (fun _ => say) h l >>= K) T) φ ≤
      ind (h ∈ level T₀ B' k) + (k * (N * ε) + ((if k = 0 then 0 else e) + c)) := by
  induction k generalizing h l T with
  | zero => rw [Nat.cast_zero, zero_mul, zero_add, if_pos rfl, zero_add]; exact hK (h, l) T a
  | succ k ih =>
    have e : (Fin.ofNat (R.more + 1) k).val = k := Nat.mod_eq_of_lt (by omega)
    show mean (lawWith _ (call (Pt.ask (Fin.ofNat _ k) h) >>= fun ch => call (Pt.next (Fin.ofNat _ k) h (say (ch :: l.map Prod.fst))) >>=
      fun h' => (digests R X).rounds k (fun _ => say) h' ((ch, say (ch :: l.map Prod.fst)) :: l) >>= K) T) φ ≤ _
    refine pass_le _ (only_call id) (Hop.leaves_true _) a fun ch T' _ a' => ?_
    refine (hop_le Pt.law (z := .next (Fin.ofNat _ k) h _) (D' := Pt.due k) (B := level T₀ B' k) (e.trans_lt k.lt_succ_self) a' (fun y hy => ⟨?_, ?_⟩)
      (level_le hT hε hB' k) fun v T'' a'' => ih (by omega) v _ T'' a'').trans ?_
    · cases y <;> simp only [Pt.due] at hy ⊢ <;> omega
    · rintro rfl; exact absurd e (ne_of_lt hy)
    · refine add_le_add (ind_mono fun n => .inl ⟨_, n, if_pos (congrArg (· + 1) e)⟩) (le_of_eq ?_)
      rw [if_neg k.succ_ne_zero]; push_cast; split <;> ring
omit hB'
/-- From the first digest to the last. With no third hash, the last digest is the one of the last round. -/
theorem chain_le (ζ : Ending X) {st σ f m0} {say : List R.Ch → R.Msg} {α a} {b : R.Mat × R.Ch → Fin S.ln → S.K}
    {a0 : R.Mat × R.Ch → X.D × List (R.Ch × R.Msg) → (R.NH → S.K) → S.K}
    {K : R.Mat × R.Ch → X.D × List (R.Ch × R.Msg) → (R.NH → S.K) → X.D → Run X R β} {B : Set X.D} {n : ℕ} (hB : B.encard ≤ n)
    (hK : ∀ M y χ h T, mean (lawWith (ro Pt.law) (K M y χ h) T) φ ≤ ind (h ∈ B)) {T} (ag : Agree (Pt.due (R.more + 2)) T₀ T) :
    mean (lawWith (ro Pt.law) (call (Pt.first st σ f m0) >>= fun h => call (Pt.one h) >>= fun M =>
      call (Pt.second h α (b M) (say [M.2])) >>= fun h => (ζ.chain R).rounds R.more (fun _ => say) h [(M.2, say [M.2])] >>= fun y =>
      (ζ.chain R).chi y.1 >>= fun χ => (ζ.chain R).third y.1 a (a0 M y χ) >>= K M y χ) T) φ ≤
    ind (T₀ (.first st σ f m0) ≠ none) + (N * ε + (N * ε + (R.more * (N * ε) + n * ε))) := by
  obtain ⟨B', e, c, hB', sum, last⟩ : ∃ (B' : Set X.D) (e c : ℝ≥0∞), mean (unif X.D) (fun h => ind (h ∈ B')) ≤ e ∧ e + c = n * ε ∧
      ∀ M (y : X.D × List (R.Ch × R.Msg)) T, Agree (Pt.due 0) T₀ T → mean (lawWith (ro Pt.law) ((ζ.chain R).chi y.1 >>= fun χ =>
        (ζ.chain R).third y.1 a (a0 M y χ) >>= K M y χ) T) φ ≤ ind (y.1 ∈ level T₀ B' 0) + c := by
    cases ζ
    case two | least => exact ⟨B, _, 0, unif_small hB hε, add_zero _, fun M y T _ => (hK ..).trans
      ((ind_mono fun h => .inr ⟨rfl, h⟩).trans le_self_add)⟩
    all_goals
      refine ⟨∅, 0, _, by simp, zero_add _, fun M y T ag => pass_le _ (only_call id) (Hop.leaves_true _) ag fun χ T _ ag =>
        (hop_le Pt.law (D' := fun _ => False) (B := B) (c := 0) (by simp [Pt.due]) ag nofun (unif_small (Y := X.D) hB hε)
          fun h T _ => ?_).trans ?_⟩
      · rw [add_zero]; exact hK ..
      · rw [add_zero]; gcongr; exact ind_mono fun n => .inl ⟨_, n, by simp [Pt.from]⟩
  refine hop_le Pt.law (D' := Pt.due (R.more + 1)) (B := used T₀ (R.more + 1)) (by simp [Pt.due]) ag (fun y hy => ⟨?_, ?_⟩) (used_le hT hε (R.more + 1))
    fun h T ag => pass_le _ (only_call id) (Hop.leaves_true _) ag fun M T _ ag => ?_
  · cases y <;> simp only [Pt.due] at hy ⊢ <;> omega
  · rintro rfl; simp [Pt.due] at hy
  refine (hop_le Pt.law (D' := Pt.due R.more) (B := level T₀ B' R.more) (by simp [Pt.due]) ag (fun y hy => ⟨?_, ?_⟩)
    (level_le hT hε hB' R.more) fun h T ag => (ζ.rounds_eq ..).symm ▸ rounds_le hT hε hB' _ (last M) R.more le_rfl h _ T ag).trans ?_
  · cases y <;> simp only [Pt.due] at hy ⊢ <;> omega
  · rintro rfl; simp [Pt.due] at hy
  · refine add_le_add (ind_mono fun n => ⟨_, n, by simp [Pt.from]⟩) (le_of_eq ?_)
    rw [← sum]; split <;> ring
end Chain

namespace Setup
variable {ζ : Ending X} (A : Setup R X ζ)
theorem only_labels {D : Pt R X → Prop} (hn : ∀ σ p s, D (.node σ p s)) (hl : ∀ σ i j s, D (.leaf σ i j s)) (σ π) :
    Only D (A.F.note σ π) := by
  refine only_bind ((A.Y.regrow_only ..).mono fun _ ⟨_, _, e, _⟩ => e ▸ hn ..) fun y => ?_
  rcases y with _ | y
  · trivial
  · exact only_bind (only_allD fun _ => only_ite (fun _ => trivial) fun _ => only_call (hl ..)) fun _ => trivial
theorem only_rounds {D : Pt R X → Prop} (ha : ∀ k h, D (.ask k h)) (hn : ∀ k h m, D (.next k h m)) (k a h l) :
    Only D ((digests R X).rounds k a h l) := by
  induction k generalizing h l with
  | zero => trivial
  | succ k ih => exact only_bind (only_call (ha ..)) fun _ => only_bind (only_call (hn ..)) fun _ => ih ..
/-- The simulator calls no counter. -/
theorem only_fresh (s) : Only (fun z => ∀ h i, z ≠ .grind h i ∧ z ≠ .delta h i) (A.fresh s) := by
  refine only_bind only_nonce fun sent => only_bind (only_salt (by simp) ..) fun σ p => ?_
  show Only _ (match A.F.found p with | some (i, c) => _ | _ => _)
  split
  · refine only_bind (only_sample _) fun o => only_bind (only_sample _) fun d =>
      only_bind ((A.Y.regrow_only ..).mono fun _ ⟨_, _, e, _⟩ => by simp [e]) fun y => ?_
    rcases y with _ | y
    · trivial
    refine only_bind ?_ fun _ => only_bind (A.only_labels (by simp) (by simp) ..) fun _ => trivial
    exact only_bind (only_allD fun _ => only_ite (fun _ => trivial) fun _ => only_call (by simp)) fun _ =>
      only_bind (only_all fun _ => only_call (by simp)) fun _ => only_bind (only_call (by simp)) fun _ =>
      only_bind (only_call (by simp)) fun _ => only_bind (only_call (by simp)) fun _ =>
      only_bind (ζ.only_rounds (by simp) (by simp) ..) fun _ => only_bind (ζ.only_chi (by simp)) fun _ =>
      only_bind (ζ.only_third (by simp)) fun _ => trivial
  · trivial
theorem leaves_allD {Z ι : Type} {V : Z → Type} {β : ι → Type} [Fintype ι] {f : (i : ι) → Prog Z V (β i)} {P : (i : ι) → β i → Prop}
    (h : ∀ i, Leaves (P i) (f i)) : Leaves (fun v => ∀ i, P i (v i)) (allD f) := by
  have (l : List ι) : Leaves (fun v => ∀ i hi, P i (v i hi)) (allD.go f l) := by
    induction l with
    | nil => exact nofun
    | cons a l ih =>
      refine Hop.leaves_bind (h a) fun x hx => Hop.leaves_bind ih fun v hv i hi => ?_
      dsimp only
      split
      · next e => subst e; exact hx
      · exact hv ..
  exact Nizk.leaves_map_iff.2 (Nizk.leaves_mono (this _) fun v hv i => hv i _)
/-- The last digest falls in a set of n values. -/
theorem fresh_digest (s T₀) {N n : ℕ} {ε : ℝ≥0∞} (hT : Tab.size T₀ ≤ N) (hε : (card X.D : ℝ≥0∞)⁻¹ ≤ ε)
    (hc : ((card S.Com : ℝ≥0∞) ^ S.τ)⁻¹ ≤ ε) {B : Set X.D} (hB : B.encard ≤ n) :
    mean (lawWith (ro Pt.law) (A.fresh s) T₀) (fun r => ind (∃ m ∈ r.1, m.h ∈ B)) ≤ ((R.more + 3) * N + n) * ε := by
  refine pass_le _ (D := Pt.due (R.more + 2)) only_nonce (Hop.leaves_true _) (fun _ _ => rfl) fun sent T _ a =>
    pass_le _ (only_salt (fun _ _ => id) ..) (Hop.leaves_true _) a fun σ T _ a => ?_
  refine (mean_lawWith_sample_seq ..).trans_le <| mean_le _ fun p _ => ?_
  rcases A.F.found p with _ | ⟨i, c⟩
  · exact (mean_pure ..).trans_le (by simp)
  simp only [mean_lawWith_sample_seq]
  let key : Pt R X → Option (Fin S.τ → S.Com) := fun | .first _ _ f _ => some fun i => f.1 i (part c i) | _ => none
  refine mean_le _ fun o _ => (mean_mono _ (g' := fun d : S.Draws => ind (d.2.2.1 ∈ {y | ∃ z, T₀ z ≠ none ∧ key z = some y}) +
    (N * ε + (N * ε + (R.more * (N * ε) + n * ε)))) fun d _ => ?_).trans ?_
  · refine pass_le _ ((A.Y.regrow_only ..).mono fun _ ⟨_, _, e, _⟩ => e ▸ id) (Hop.leaves_true _) a fun y T _ a => ?_
    rcases y with _ | y
    · exact (mean_pure ..).trans_le (by simp)
    obtain ⟨fix, garbled, hidden, α, a₀, pads⟩ := d
    simp only [Ops.look, LawfulMonad.bind_assoc, pure_bind]
    refine pass_le _ (only_allD fun _ => only_ite (fun _ => trivial) fun _ => only_call id)
      (leaves_allD (P := fun y v => y.2 = part c y.1 → v.1 = hidden y.1) fun y => ?_) a fun t T ht a =>
      pass_le _ (only_all fun _ => only_call id) (Hop.leaves_true _) a fun z T _ a => ?_
    · split
      · exact fun _ => rfl
      · next h => exact Nizk.leaves_mono (Hop.leaves_true _) fun _ _ e => absurd e h
    refine (chain_le hT hε ζ hB (fun M y χ h T => ?_) a).trans ?_
    · exact mean_le _ fun r hr => ind_mono fun ⟨m, hm, e⟩ => lawWith_leaves (P := fun r => ∀ m ∈ r, m.h ∈ B → h ∈ B)
        (Hop.leaves_map _ fun _ m e => by cases e; exact id) _ r hr m hm e
    · gcongr; exact ind_mono fun n => ⟨_, n, congrArg some (funext fun i => ht ⟨i, _⟩ rfl)⟩
  · rw [mean_add_const, show (mean (unif S.Draws) fun d => ind (d.2.2.1 ∈ {y | ∃ z, T₀ z ≠ none ∧ key z = some y})) =
      mean (unif (Fin S.τ → S.Com)) fun y => ind (y ∈ {y | ∃ z, T₀ z ≠ none ∧ key z = some y}) by
        simp only [mean_unif_prod, mean_const]]
    refine (add_le_add_left (unif_small (i := inferInstance) (keyed_card key hT) (by simpa using hc)) _).trans (le_of_eq (by ring))
variable {A}
/-- The last digests of the proofs in the list. -/
def digestsOf (l : A.Sim) : List X.D := l.filterMap fun y => y.2.map (·.h)
theorem jobs_sublist (L : List (A.St × A.W)) (l : A.Sim) : ((jobs L l).map (·.m.h)).Sublist (digestsOf l) := by
  induction l generalizing L with
  | nil => cases L <;> exact .slnil
  | cons y l ih =>
    rcases L with _ | ⟨x, L⟩
    · exact List.nil_sublist _
    · rcases y with ⟨s, _ | m⟩
      · exact ih L
      · exact (ih L).cons_cons _
theorem set_ground {l : A.Sim} {h} (hh : h ∈ digestsOf l) (i) : A.Γ.set l (.grind h i) ≠ none ∧ A.Γ.set l (.delta h i) ≠ none := by
  obtain ⟨⟨s, y⟩, hy, e⟩ := List.mem_filterMap.1 hh
  obtain ⟨m, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
  constructor <;> intro n <;> have := List.findSome?_eq_none_iff.1 n _ hy <;> exact nomatch (if_pos rfl).symm.trans this
variable (A)
theorem clash_rare : A.Clash := fun ns ε hU hs hε hc G α RG E B q n₀ hB => by
  let N := q + n₀ * ns
  let C (l : A.Sim) (T : Tab (Pt.Ans (R := R) (X := X))) : Prop :=
    (∃ h ∈ digestsOf l, ∃ i, T (.grind h i) ≠ none ∨ T (.delta h i) ≠ none) ∨ ¬ (digestsOf l).Nodup
  let δ : ℝ≥0∞ := ((R.more + 4) * N + n₀) * ε
  refine (A.Γ.potential Pt.law ns N (Inv := fun n _ (l : A.Sim) => l.length + n ≤ n₀) (f := fun L t => ind (clash (L, t)))
    (Ψ := fun _ n _ t T => ind (C t.sim T) + n * δ)
    (fun q n L t T z _ _ => mean_le _ fun r hr => ?_) (fun q n L t T s w h hl _ => ?_)
    (fun n _ (l : A.Sim) s _ h _ => Nizk.leaves_mono (simulate_leaves s l) fun r hr => ?_) (fun _ _ _ h => by omega)
    (fun _ _ _ _ _ => by gcongr; omega) (fun _ _ L t T h _ => le_trans (ind_mono fun c => ?_) le_self_add) E B hB le_rfl
    (by show 0 + n₀ ≤ n₀; omega)).trans ?_
  · obtain ⟨e, e'⟩ := A.Γ.mem_query _ hr
    rw [e]; gcongr
    rcases e' with ⟨-, -, e'⟩ | ⟨n, -, e'⟩
    · rw [e']
    · refine ind_mono (Or.imp_left fun ⟨h, hh, i, c⟩ => ⟨h, hh, i, ?_⟩)
      have e1 : r.2 = update T z (some r.1.1) := (mem_ro _ e').1
      rwa [e1, update_of_ne (show Pt.grind h i ≠ z by rintro rfl; exact (set_ground hh i).1 n),
        update_of_ne (show Pt.delta h i ≠ z by rintro rfl; exact (set_ground hh i).2 n)] at c
  · refine step_le hU (s := s) (l := t.sim) _ (c := ind (C t.sim T) + (n + 1 : ℕ) * δ) (φ := fun l T => ind (C l T) + n * δ)
      (fun _ => by gcongr; omega) ?_
    have hT : Tab.size T ≤ N := h.1.size.trans (by have := h.2 hs; exact_mod_cast (by omega))
    let key : Pt R X → Option X.D := fun | .grind h _ => some h | .delta h _ => some h | _ => none
    let D : Set X.D := {y | ∃ z, T z ≠ none ∧ key z = some y} ∪ (digestsOf t.sim).toFinset
    have hD : D.encard ≤ (N + n₀ : ℕ) := by
      refine (Set.encard_union_le ..).trans ?_
      rw [Nat.cast_add, Set.encard_coe_eq_coe_finsetCard]
      gcongr
      · exact keyed_card key hT
      · exact (List.toFinset_card_le _).trans ((List.length_filterMap_le ..).trans (by omega))
    rw [mean_add_const, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _), ← add_assoc]
    gcongr
    refine (mean_mono _ fun r hr => (ind_mono fun c => ?_).trans (ind_or_le (C t.sim T) (∃ m ∈ r.1, m.h ∈ D))).trans ?_
    · have k (h i) : r.2 (.grind h i) = T (.grind h i) ∧ r.2 (.delta h i) = T (.delta h i) :=
        ⟨(A.only_fresh s).keeps _ hr fun a => (a h i).1 rfl, (A.only_fresh s).keeps _ hr fun a => (a h i).2 rfl⟩
      simp only [C, k] at c ⊢
      rcases e : r.1 with _ | m <;> rw [e] at c
      · exact .inl c
      · rcases c with ⟨h, hh, i, c⟩ | c
        · rcases List.mem_cons.1 hh with rfl | hh
          · exact .inr ⟨m, rfl, .inl (c.elim (⟨_, ·, rfl⟩) (⟨_, ·, rfl⟩))⟩
          · exact .inl (.inl ⟨h, hh, i, c⟩)
        · by_cases a : m.h ∈ digestsOf t.sim
          · exact .inr ⟨m, rfl, .inr (List.mem_toFinset.2 a)⟩
          · exact .inl (.inr fun b => c (List.nodup_cons.2 ⟨a, b⟩))
    rw [mean_add, mean_const]
    gcongr
    exact (A.fresh_digest s T hT hε hc hD).trans (le_of_eq (by simp only [δ]; push_cast; ring))
  · rcases hr with e | ⟨m, e⟩ <;> rw [e]
    · omega
    · rw [List.length_cons]; omega
  · rcases c with ⟨j, hj, z, hz, i, c⟩ | c
    · refine .inl ⟨j.m.h, (jobs_sublist ..).subset (List.mem_map_of_mem hj), i, ?_⟩
      have := h.1.1 z hz
      exact c.imp (fun e => by rw [← e, this]; nofun) fun e => by rw [← e, this]; nofun
    · exact .inr fun b => c (List.pairwise_map.1 (b.sublist (jobs_sublist ..)))
  · rw [ind_neg (fun c => c.elim (fun ⟨_, h, _⟩ => nomatch h) fun c => c .nil), zero_add]
    simp only [δ, N]; push_cast; rw [mul_assoc]
end Setup
end Vrf.Vole
