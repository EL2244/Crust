import Vrf.Vole.AesHide.Statement.QuantumPins
import Vrf.Vole.AesHide.Proof.Quantum.Sim
import Vrf.Vole.AesHide.Proof.Quantum.Ends
import Vrf.Vole.AesHide.Witness.Pins
import Vrf.Vole.AesHide.Witness.Premises
import Vrf.Qrom.Counted
/-! # Witnesses and pins for the bound against quantum queries -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Function Moves
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params}

theorem quantumInhabited : QuantumInhabited := fun P => by
  have l : Lot P := ⟨0, 1, 0, 0, 0⟩
  exact ⟨⟨l⟩, ⟨[]⟩, fun _ _ => ⟨fun _ => pure none⟩, fun s =>
    ⟨⟨⟨l, made 1 s 0 (l.plan, 0, Classical.arbitrary _) 0 0, []⟩⟩, ⟨.inl (s, 0)⟩⟩⟩
theorem quantumPremises : QuantumPremises := fun x hx => by
  obtain ⟨P, h1, h2, -, -, -, -, -, f1, f2, f3, ok, ex, gr, -, -, -, s, hs, -⟩ := premises x hx
  have := finite_pt P
  obtain ⟨w, tr, hw⟩ := hs (num 2)
  have two : num 2 ≠ 0 ∧ num 2 ≠ num 1 := ⟨fun h => absurd (congrFun h 1) (by decide), fun h => absurd (congrFun h 1) (by decide)⟩
  refine ⟨P, h1, h2, ⟨Fintype.ofFinite _⟩, ⟨Fintype.ofFinite _⟩, ok, ex, gr, Math.steady_fixed _, s, w, fun s' => ⟨trivial, fun y hy => ?_⟩,
    fun s' y hy => ?_, ?_, ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  · obtain ⟨rfl, e⟩ := Option.ite_none_right_eq_some.1 hy
    cases e; exact ⟨tr, fun _ => (show w ∘ .inl ≠ 0 from hw ▸ two.1)⟩
  · obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 hy
    cases e; exact hw ▸ two
  · have c := Qrom.counting.2.1 _ _ _ (twice (P := P) s)
    refine ((c _ _).2 0 0 0 2 ((c _ _).1 2 ?_)).1 _ _ _ _ zero_le_one zero_le_one zero_le_one le_rfl
    exact ⟨one_le_two, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem veilPins : VeilPins := fun P _ s g => by
  constructor
  · refine ext_mean fun φ => ?_
    rw [veiled, fixed_bind, Math.fixed_sample, mean_bind, ← Math.mean_unif_update s, mean_comm]
    refine mean_congr _ fun σ _ => (mean_congr _ fun T _ => ?_).trans (mean_const (unif (P.St → Dg)) _)
    have : veil (RG := fun _ : Empty => Unit) (update T s σ) [] (.inl (.salt s)) = pure σ := by simp [veil]
    show mean (fixed g (Prod.fst <$> ((·, []) <$> veil _ [] (.inl (.salt s)) >>= _))) φ = _
    rw [this]; exact mean_pure ..
  · rw [veiled, fixed_bind, Math.fixed_sample]
    refine .trans (congrArg _ (funext fun T => ?_)) (PMF.bind_const ..)
    have : veil (RG := fun _ : Empty => Unit) T [s] (.inl (.salt s)) = loneHash (.inl (.salt s)) := by simp [veil, loneHash]
    show fixed g (Prod.fst <$> ((·, [s]) <$> veil _ [s] (.inl (.salt s)) >>= _)) = _
    rw [this]; rfl

variable [Fintype (Pt P)] {ν : ℕ}
abbrev lonely (g : Ω P) := Math.join (fun _ : Empty => ()) (tab g)
theorem pr_alone (p : World (fun _ : Empty => Unit) (V P) Prop) : (alone P).Pr p = (mean (μ P) fun ω => mean (fixed (lonely ω) p) ind).toReal := by
  refine congrArg ENNReal.toReal ((mean_ind_true _).symm.trans ((bridge Env.closed p ind).trans (mean_congr _ fun ω _ => ?_)))
  refine (mean_congr _ fun e _ => ?_).trans (mean_const Env.closed.start _)
  induction p with
  | ret => exact (mean_pure ..).trans (mean_pure ..).symm
  | draw l k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b).trans (mean_bind ..).symm)
  | ask c k ih =>
    rcases c with c | c
    · exact c.elim
    · exact (mean_bind ..).trans ((mean_pure ..).trans (ih _))
omit [Fintype (Pt P)] in
theorem real_request (s : P.St) (w) (g : Ω P) : fixed (lonely g) (proving (only s w) (ops P).prove (.prove s ())) =
    .pure (val (tab g) ((ops P).prove (say s) w)) := by
  simp only [proving]
  rw [fixed_bind, fixed_wit (p := only s w s) _ _ trivial, PMF.pure_bind]
  show fixed _ (Option.elim (if s = s then _ else _) _ _) = _
  rw [if_pos rfl]
  exact (fixed_own ..).trans (fixed_eq_val _ (noDraw_prove (say s) w))
variable {g : Ω P} {f : (c : Probes P Empty) → World (fun _ => Unit) (V P) (Replies P (fun _ => Unit) c)}
  (hf : ∀ z, fixed (lonely g) (f (.inl (.hash z))) = .pure (tab g z))
theorem host_hash (z l v) (h : fixed (lonely g) ((answer ν l z).via f) = .pure v) : 
    fixed (lonely g) ((simHost ν (.hash z) l).via f) = .pure (v, l) :=
  (fixed_mapped ..).trans (by rw [h, PMF.pure_map])
include hf
omit [Fintype (Pt P)] in
theorem plain_on (z) : fixed (lonely g) ((plainly z).via f) = .pure (tab g z) := by rw [plainly, via_call]; exact hf z
theorem keep_nil (s σ) : fixed (lonely g) ((keep ν [] s σ).via f) =
    (lots σ).bind fun t => (unif (Open P × P.S.Draws)).map fun x => keptOn s t x g := by
  simp only [keep, via_bind, via_sample, fixed_bind, Math.fixed_sample]
  refine congrArg _ (funext fun t => congrArg _ (funext fun x => ?_))
  simp only [keptOn, comp]
  generalize (faker P).found t.plan = u
  rcases u with _ | y
  · rfl
  simp only [Option.elim_some, Option.map_some]
  generalize hp : rest s 0 (t.plan, x) y.1 y.2 = p
  have nd : NoDraw p := hp ▸ noDraw_rest s 0 (t.plan, x) y.1 y.2
  have vr (ω : Ω P) : made ω s 0 (t.plan, x) y.1 y.2 = val (tab ω) p := hp ▸ (val_rest ω s 0 (t.plan, x) y.1 y.2).symm
  rw [vr]
  clear vr hp
  refine (fixed_mapped ..).trans ?_
  rw [fixed_twice _ _ _ (tab (cover t.D.five (patch t.D.places t.B g))), fixed_eq_val _ (noDraw_record nd _),
    val_record, List.append_nil, PMF.pure_map]
  intro z
  rw [tab_cover, answer_nil]
  rcases Option.or _ _ with _ | v; exacts [plain_on hf z, rfl]
theorem host_request {s : P.St} {a} (hs : fixed (lonely g) (f (.inl (.said s))) = .pure (some a)) (φ) :
    mean (fixed (lonely g) ((simHost ν (.prove s ()) []).via f)) φ = mean (unif Dg) fun σ => mean (lots σ) fun t => mean (unif (Open P × P.S.Draws)) fun x =>
      φ ((keptOn s t x g).map (·.m.π), [(s, σ, keptOn s t x g)]) := by
  simp only [simHost, List.find?_nil, via_bind, via_sample, via_call, fixed_bind, Math.fixed_sample, hs, PMF.pure_bind,
    Option.elim_some, keep_nil hf, mean_bind, mean_map, via_pure, Math.fixed_pure, mean_pure]
omit hf
omit [Fintype (Pt P)] in
theorem kept_spec {s : P.St} {t : Lot P} {x y} (h : keptOn s t x g = some y) :
    y.toLot = t ∧ y.m.o = x.1 ∧ ∃ e ∈ y.log, e.1 = .inl (.salt s) := by
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 h
  have (u : (z : Z P) → V P z) (f : Dg → Prog (Z P) (V P) (Made P)) : ∃ e ∈ trace u (hash (.salt s) >>= f), e.1 = .inl (.salt s) :=
    ⟨⟨_, u _⟩, by rw [trace_bind, trace_hash]; exact List.mem_append_right _ (.head _), rfl⟩
  exact ⟨rfl, rfl, this _ _⟩
theorem mem_lots {σ} {t : Lot P} (h : t ∈ (lots σ).support) : t.D.1 = σ := by
  obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; rfl
omit [Fintype (Pt P)] in
theorem salt_after {s : P.St} {σ} {t : Lot P} (h : t.D.1 = σ) (x) :
    answer (RG := fun _ : Empty => Unit) ν [(s, σ, keptOn s t x g)] (.inl (.salt s)) = pure σ := by
  generalize e : keptOn s t x g = y
  rcases y with _ | y
  · rw [answer_salt, if_pos rfl]
  · obtain ⟨rfl, -, l⟩ := kept_spec e
    have : y.shown (.inl (.salt s)) = some σ := by simp only [Kept.shown, if_pos l, Links.at, h]; rfl
    rw [answer_hash _ _ _ _ _ _ (fun _ _ e => by cases e), below, this]; rfl
omit [Fintype (Pt P)] in
theorem said_only (s : P.St) (w) (g : Ω P) : fixed (lonely g) (replies (only s w) (.inl (.said s))) = .pure (some (say s).2) := by
  rw [fixed_eq_val _ (noDraw_replies (wit := only s w) (fun _ => trivial) _)]
  simp only [replies, Wits.answer, val_map, val_side, only, val_pure]; erw [if_pos rfl]; rfl
theorem unveiled : Unveiled := fun P _ ν s w => by
  rw [pr_alone, pr_alone]
  constructor
  · refine .trans (congrArg _ ((mean_congr _ fun g _ => ?_).trans (mean_const (μ P) 1))) ENNReal.toReal_one
    simp only [twice, loneHash, loneAsk]
    erw [via_bind, via_call, fixed_bind, PMF.pure_bind, via_bind, via_call, fixed_bind, real_request, PMF.pure_bind]
    exact (mean_pure ..).trans (ind_pos rfl)
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun g _ => ?_)
    have hf (z) : fixed (lonely g) (replies (only s w) (.inl (.hash z))) = .pure (tab g z) := rfl
    rw [simulate, fixed_served, mean_map, twice, loneHash, lawWith_call_seq]
    rw [host_hash (.inl (.salt s)) [] _ (by rw [answer_nil]; exact plain_on hf _), PMF.pure_bind, loneAsk, lawWith_call_seq, mean_bind,
      host_request hf (said_only s w g)]
    refine le_trans (mean_mono _ (g' := fun σ : Dg => ind (σ = g.1 (.salt s))) fun σ _ => mean_le _ fun t ht => mean_le _ fun x _ => ?_) ?_
    · have a := host_hash (ν := ν) (g := g) (f := replies (only s w)) (.inl (.salt s)) [(s, σ, keptOn s t x g)] σ (by rw [salt_after (mem_lots ht) x]; rfl)
      generalize keptOn s t x g = y at a ⊢
      erw [lawWith_call_seq, a, PMF.pure_bind]
      exact (mean_pure ..).le.trans (ind_mono Eq.symm)
    · refine (mean_shift_group (fun σ : Dg => σ) Equiv.addRight (fun _ _ => rfl) _).trans_eq ?_
      rw [card_dg]; simp
omit [Fintype (Pt P)] in
theorem top_of (g : Ω P) (s : P.St) (w) (i : Fin P.G.τ) {π} (hπ : val (tab g) ((ops P).prove (say s) w) = some π) :
    let a : Blk := g.2.2 (g.1 (.coins (g.1 (.salt s)) (w ∘ .inl))) (num i)
    (π.opening : P.G.Pos → Blk) ⟨i, 0⟩ = a ∨ (π.opening : P.G.Pos → Blk) ⟨i, 0⟩ = a + w ∘ .inl := by
  intro a
  obtain ⟨c, h⟩ := opening_of (ops P) (tab g) (say s) w (π := π) hπ
  have top (σ a o) (h : val (tab g) ((ops P).T.reveal σ a (w ∘ .inl) c) = some o) :
      (o : P.G.Pos → Blk) ⟨i, 0⟩ = (a : Fin P.G.τ → Blk) i + (part c i 0 + 1) • (w ∘ .inl) := by
    simp only [ops, leanTrees, val_map, val_allD] at h
    cases h; exact reveal_top ..
  have v : (val (tab g) ((ops P).coins (say s).1 (val (tab g) ((ops P).salt (say s).1 (val (tab g) (ops P).nonce))) w)).1 i = a := by
    simp only [ops, val_bind, val_pure, val_all]; rfl
  rw [top _ _ _ h, v]
  rcases (by decide +kernel : ∀ b : F2, b + 1 = 0 ∨ b + 1 = 1) (part c i 0) with b | b <;> rw [b]
  · exact .inl ((congrArg _ (zero_smul ..)).trans (add_zero _))
  · exact .inr (congrArg _ (one_smul ..))
omit [Fintype (Pt P)] in
theorem refused {β : Type} (wit) (s : P.St) (δ) (yes : _ → Sim P (fun _ : Empty => Unit) β) (no) :
    fixed (lonely g) ((trying (.inl (s, δ)) yes no).via (refusing wit)) = fixed (lonely g) (no.via (refusing wit)) := by
  rw [trying, via_bind, via_call, fixed_bind]; exact PMF.pure_bind ..
omit [Fintype (Pt P)] in
theorem below_nil (wit) (y : Kept P) (z) (h : y.D.at z = none) : fixed (lonely g) ((below ν [] y z).via (refusing wit)) =
    .pure (if y.D.Starts z then tab y.B z else tab g z) := by
  simp only [below, Kept.shown, h, ite_self, Option.none_or]
  split
  · rfl
  · rw [Option.elim_none, answer_nil]; rfl
theorem untried : Untried := fun P _ _ ν s w i hν => by
  rw [pr_alone, pr_alone]
  constructor
  · refine .trans (congrArg _ ((mean_congr _ fun g _ => ?_).trans (mean_const (μ P) 1))) ENNReal.toReal_one
    erw [veiled, via_bind, via_sample, fixed_bind, Math.fixed_sample, mean_bind]
    refine (mean_congr _ fun T _ => ?_).trans (mean_const _ 1)
    refine (congrArg (mean · ind) (fixed_served ..)).trans ((mean_map ..).trans ?_)
    have r : fixed (lonely g) ((veilHost T (.prove s ()) []).via (proving (only s w) (ops P).prove)) =
        .pure (val (tab g) ((ops P).prove (say s) w), [s]) := by
      refine (fixed_mapped ..).trans ?_
      erw [via_call, real_request, PMF.pure_map]
    have h (z) (e : veil (RG := fun _ : Empty => Unit) T [s] z = loneHash z) :
        fixed (lonely g) ((veilHost T (.hash z) [s]).via (proving (only s w) (ops P).prove)) = .pure (tab g z, [s]) := by
      refine (fixed_mapped ..).trans ?_
      rw [e]; exact PMF.pure_map ..
    rw [again, loneAsk, lawWith_call_seq, r, PMF.pure_bind, loneHash, lawWith_call_seq, h _ (by simp [veil, loneHash]), PMF.pure_bind,
      loneHash, lawWith_call_seq, h _ rfl, PMF.pure_bind, loneHash, lawWith_call_seq, h _ rfl, PMF.pure_bind]
    exact (mean_pure ..).trans (ind_pos fun π hπ => top_of g s w i hπ)
  · have s0 : 0 ≤ (faker P).stuck := ENNReal.toReal_nonneg
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun g _ => ?_)
    have hf (z) : fixed (lonely g) (refusing (only s w) (.inl (.hash z))) = .pure (tab g z) := rfl
    rw [simulate, fixed_served, mean_map, again, loneAsk, lawWith_call_seq, mean_bind]
    erw [host_request hf (f := refusing (only s w)) (said_only s w g)]
    refine mean_le _ fun σ _ => le_trans (mean_mono _ (g' := fun t : Lot P => ind ((faker P).found t.plan = none) + 2 * (1 / 2 ^ 128))
      fun t ht => ?_) ?_
    · have hσ := mem_lots ht
      let κ : Dg := t.B.1 (.coins σ (w ∘ .inl))
      let z : Z P := .inr (.inr (κ, true, num i))
      let a : V P z := if t.D.Starts z then tab t.B z else tab g z
      by_cases st : (faker P).found t.plan = none
      · exact (mean_le_one _ fun _ => mean_ind_le_one _ _).trans (by rw [ind_pos st]; exact le_self_add)
      refine le_add_left (le_trans (mean_mono _ fun x _ => ?_) (mean_mem_le _ (fun x : Open P × P.S.Draws => x.1 ⟨i, 0⟩)
        (mean_shift _ (nudge ⟨i, 0⟩) fun _ _ => by rw [nudge_fst, Pi.add_apply, Pi.single_eq_same]) [a, a + w ∘ .inl]))
      have h1 := host_hash (ν := ν) (g := g) (f := refusing (only s w)) (.inl (.salt s)) [(s, σ, keptOn s t x g)] σ (by rw [salt_after hσ x]; rfl)
      have ne : keptOn s t x g ≠ none := fun e => st (Option.map_eq_none_iff.1 e)
      have sp := @kept_spec P g s t x
      generalize keptOn s t x g = y at h1 ne sp ⊢
      obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 ne
      obtain ⟨rfl, ho, -⟩ := sp rfl
      have h2 := host_hash (ν := ν) (g := g) (f := refusing (only s w)) (.inl (.coins σ (w ∘ .inl))) [(s, σ, some y)] κ (by
        rw [answer_coins, if_pos hσ.symm, refused, below_nil _ _ _ rfl, if_pos (show y.D.Starts (.inl (.coins σ _)) from hσ.symm)]; rfl)
      have h3 := host_hash (ν := ν) (g := g) (f := refusing (only s w)) (.inr (.inr (κ, true, num i))) [(s, σ, some y)] a (by
        obtain ⟨ν, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
        by_cases e : ∃ δ, κ = y.κ δ
        · rw [answer_hi_succ _ _ _ _ _ _ _ e, refused, below_nil _ _ _ rfl]
        · rw [answer_hi _ _ _ _ _ _ _ e, below_nil _ _ _ rfl])
      erw [lawWith_call_seq, h1, PMF.pure_bind, lawWith_call_seq, h2, PMF.pure_bind, lawWith_call_seq, h3, PMF.pure_bind]
      refine (mean_pure ..).le.trans (ind_mono fun h => ?_)
      have := h y.m.π rfl
      rw [← ho]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact this
    · have f := frac 2 128
      simp only [mean_add_const, lots, mean_bind, mean_map, Lot.plan, mean_const]
      rw [ENNReal.ofReal_add s0 (by positivity), mul_one_div]
      exact add_le_add (mean_le _ fun D _ => (by simpa only [planOf] using (stuck_eq (P := P) D.2.2).le)) (le_of_eq (by exact_mod_cast f))
end Vrf.Vole.Cipher
