import Vrf.Ring.Quantum.Proof.Trees.Opens
import Vrf.Ring.Quantum.Proof.Trees.Rooted
import Vrf.Ring.Proof.Instance
/-! # The counts, the bounds, and the model's proofs -/
noncomputable section
namespace Vrf.Ring.Opened
open Vrf.Ring.Scheme Vrf.Ring.Owned
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom Vrf.Vole
open Quantum (Tabled)
open scoped ENNReal
theorem found_calls {W : Ideal.World} {K X M V Y : Type} {S : Scheme W K X M V} {O : S.Opener} {m : W.Z ⊕ (S.Z ⊕ O.I) ⊕ X × V → Bool} {r i e f}
    (hr : ∀ g, Law.Calls (fun z => m (.inl z)) (S.T.root g).prog r) (hi : ∀ s, Law.Calls (fun z => m (.inl z)) (S.inst s).prog i)
    (he : ∀ s π, Law.Calls (fun c => m (.inr (.inl c))) (O.extract s π) e) (hf : ∀ k, Law.Calls (fun z => m (.inl z)) (S.F k none).prog f) (u) :
    Law.Calls m (O.found (Y := Y) u) (r + (i + (e + f))) := by
  refine lawCalls_bind (Owned.calls_up (fun _ => rfl) (hr _)) fun _ => lawCalls_bind (Owned.calls_up (fun _ => rfl) (hi _)) fun _ =>
    lawCalls_bind (Owned.calls_own (o := fun c => m (.inr c)) (fun _ => rfl) (Owned.calls_up (fun _ => rfl) (he ..))) fun w => ?_
  cases w.filter _
  exacts [trivial, lawCalls_map _ (Owned.calls_up (fun _ => rfl) (hf _))]
theorem calls_both {Q Q' α : Type} {R : Q ⊕ Q' → Type} {p : Prog _ R α} {a i} (h : Law.Calls Sum.isLeft p a) (h' : Law.Calls Sum.isRight p i) :
    Law.Calls Qrom.all p (a + i) := by
  induction p generalizing a i with
  | ret => trivial
  | draw _ _ ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih =>
    have := h.1; have := h'.1
    cases x <;> exact ⟨by simp_all; omega, fun v => lawCalls_mono (ih v (h.2 v) (h'.2 v)) (by simp_all; omega)⟩
theorem rootedLifts : RootedLifts := by
  intro W K X M V Y _ _ _ _ ⟨S, L, O, E₀, a, i, pl, op, tb⟩ A j q d h n sh
  have ext {o m e} (k : ∀ x, Reads Qrom.all m (O.into (Y := Y) x) (if o x then 1 else 0)) (c : Counted Qrom.all o j q d h A)
      (hf : ∀ u, Law.Calls m (O.found (Y := Y) u) e) : Counted Qrom.all m j q d (h + n * e) (L.extracted O A) := by
    have := c.via (f := O.into) (a' := Qrom.all) (o' := m) (k := 1) k
    rw [mul_one, one_mul] at this
    exact counted_leaves this (Normal.leaves_via sh _) fun l hl => lawCalls_map _ (lawCalls_mono (calls_each hf _)
      (Nat.mul_le_mul_right _ ((List.length_filterMap_le ..).trans hl)))
  refine ⟨Normal.tabled_beside (under_tabled tb (expand_plain O op)) _, Normal.leaves_via (Hop.leaves_bind sh fun l hl => ?_) _,
    fun c => ⟨?_, ?_⟩, fun o f i' w r co c => ?_⟩
  · have := (List.length_filterMap_le L.sub l).trans hl
    generalize l.filterMap L.sub = l' at this
    clear hl sh ext
    induction l' generalizing n with
    | nil => exact this
    | cons u l' ih => exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (ih _ le_rfl) fun _ k => (Nat.succ_le_succ k).trans this
  · have := (c.bind (n := 0) (f := fun l => handed Y (l.filterMap L.sub)) fun l => lawCalls_mono (calls_each (a := 0) (fun _ => lawCalls_map _
      (Owned.calls_up (o := second) (fun | .inl _ | .inr _ => rfl) (Owned.calls_pub (fun _ => rfl) _))) _) le_rfl).via
      (f := toWide) (a' := Qrom.all) (o' := second) (k := 1) fun | .inl (.inl _) | .inl (.inr _) | .inr _ => ⟨rfl, le_rfl, fun _ => trivial⟩
    rwa [mul_one, one_mul] at this
  · have := ext (m := O.onProof) (fun | .inl (.inl _) | .inl (.inr _) | .inr _ => ⟨rfl, le_rfl, fun _ => trivial⟩) c
      (found_calls (fun _ => Owned.calls_none _) (fun _ => Owned.calls_none _) (fun _ _ => calls_both (op.hashes ..) (op.inverses ..)) fun _ => Owned.calls_none _)
    simp only [zero_add, add_zero] at this
    exact ⟨this.map _, this.map _⟩
  · have := ext (m := O.onWorld o) (fun
        | .inl (.inl z) => ⟨rfl, by cases e : o z <;> simp [e, onWorld, Opener.onWorld], fun _ => trivial⟩
        | .inl (.inr _) | .inr _ => ⟨rfl, le_rfl, fun _ => trivial⟩) c
      (found_calls (fun _ => (co.root _).law) (fun _ => (co.inst _).law) (fun _ _ => Owned.calls_none _) fun _ => (co.F ..).law)
    simp only [zero_add, ← add_assoc] at this
    exact ⟨this.map _, this.map _⟩
theorem rootedBound : RootedBound := by
  intro W K X M V Y _ _ _ _ T b st ex hs q d h n
  have miss (A) (sh : Leaves (·.length ≤ n) A) (c : Counted Qrom.all onProof 1 q d h A) :
      T.O.missed (outerHash X V Y) T.E₀ (T.L.prover A) + qstray T.S.T (T.O.side T.E₀) (T.L.strayer T.O A) ≤ b q d h n + st (T.L.strayer T.O A) :=
    have l := rootedLifts W K X M V Y T A 1 q d h n sh
    add_le_add (ex _ _ _ _ _ _ _ _ (Quantum.Lifting.tabled_random ..) (l.2.2.1 c).1 l.2.1) (hs _)
  have u := qRooted W K X M V Y T
  refine ⟨fun A sh c => ⟨(u.1 A).1.trans (add_le_add (miss _ sh c) le_rfl), (u.1 A).2.trans (add_le_add (miss _ sh c) le_rfl)⟩,
    fun N B β A q' d' h' p sh c c' => ?_⟩
  have lf := ((qLifts W K X M V Y N B T.S T.L 1 q d h n 0 0).2 A).2 β onProof
  have pl := ((qLifts W K X M V Y N B T.S T.L 1 q' d' h' n 0 0).2 A).1 sh c'
  have one (Φ) := ((u.2 N B β Φ A).trans (add_le_add (add_le_add le_rfl (miss _ (lf.2 sh) (lf.1 c))) le_rfl)).trans_eq (add_assoc ..)
  have tb := side_tabled (Y := Y) T.E₀ T.tabled
  exact ⟨one, fun j x D hx hD => (one _).trans (add_le_add
      (by exact_mod_cast qTrialHits _ X V Y N B _ _ β j x D p _ q' d' _ tb hx hD pl) le_rfl),
    fun m c input D η hD sp => (one _).trans (add_le_add
      (by exact_mod_cast qTrialSteers _ X V Y N B _ _ β m c input D p η _ q' d' _ tb hD sp pl) le_rfl)⟩
theorem chance_mono {W : Ideal.World} {G α : Type} {RG : G → Type} (E : Env G RG) (B : Prog _ (Two W.R RG) α) {φ ψ : W.Ω → α → Prop}
    (h : ∀ ω a, φ ω a → ψ ω a) : (chanceBy W E fun ω => φ ω <$> B) ≤ chanceBy W E fun ω => ψ ω <$> B := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [← mean_ind_true, mean_bind, law_map, mean_map]
  exact mean_mono _ fun ω _ => mean_ind_mono _ fun a _ => h ω a
theorem qStrays : QStrays := fun W V G RG E N B => le_antisymm ((chance_mono E B (ψ := fun _ _ => False)
    fun _ _ ⟨_, p, _, _, n, o⟩ => n (List.mem_ofFn.2 ⟨p, o⟩)).trans_eq (by
      simp only [chanceBy, ← mean_ind_true, mean_bind, law_map, mean_map]; simp)) ENNReal.toReal_nonneg

theorem extracts_of {W : Ideal.World} {K X M V : Type} {S : Scheme W K X M V} (O : S.Opener) {ν b a i} (pv : ∀ s π, NoDraw (S.Γ.verify s π))
    (op : O.Plain a i) (H : ∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : Prog _ (Two RG S.RZ) (List (S.St × S.Pf)))
      (list : List (S.St × S.Pf) → List ((S.St × S.C) × S.Pf)) q d h n (fin : _ → Prog _ S.RZ Prop), Tabled E Qrom.all →
      Counted Qrom.all Sum.isRight 1 q d h B → Leaves (fun x => (list x).length ≤ n) B → (∀ x, NoDraw (fin x)) →
      (∀ g x, val g (fin x) → ∃ y ∈ list x, val g (S.Γ.verify y.1 y.2) = true ∧
        ¬ ∃ w ∈ val (fun c => val g (O.expand c)) (O.extract y.1 y.2), S.rel y.1 w) →
      (Core.beside E (.random ν)).Pr (B >>= fun x => own (fin x)) ≤ b q d h n) : O.Extracts (.random ν) b := by
  intro G RG E B q d h n hE c sh
  let test (y : S.St × S.C) (π : S.Pf) : Prog _ S.RZ Prop := do
    let ok ← S.Γ.verify y π; let w ← (O.extract y π).via O.expand; pure (ok = true ∧ ¬ ∃ w' ∈ w, S.rel y w')
  have pt (y π) : NoDraw (test y π) := noDraw_bind (pv ..) fun _ => noDraw_bind (noDraw_via (expand_plain O op) (op.extract ..)) fun _ => trivial
  have one (ω) := H G RG E ((B.via assoc).via (Math.fill (W.g ω))) (List.map fun x => ((x.1, (S.inst x.1).val ω), x.2)) q d h n
    (fun l => Core.anyOf l fun x => test (x.1, (S.inst x.1).val ω) x.2) hE (by
    simpa using (c.via (f := assoc) (a' := Qrom.all) (o' := Sum.elim (fun _ => false) Sum.isRight) (k := 1)
      fun | .inl (.inl _) | .inl (.inr _) | .inr _ => ⟨rfl, le_rfl, fun _ => trivial⟩).via (f := Math.fill (W.g ω)) (a' := Qrom.all)
      (o' := Sum.isRight) (k := 1) fun | .inl _ => trivial | .inr (.inl _) | .inr (.inr _) => ⟨rfl, le_rfl, fun _ => trivial⟩)
    (by simpa only [List.length_map] using Normal.leaves_via (Normal.leaves_via sh _) _) (fun l => plain_anyOf _ fun _ => pt ..) fun g l k => by
      obtain ⟨x, hx, k⟩ := (val_anyOf ..).1 k
      exact ⟨_, List.mem_map_of_mem hx, by simpa only [test, val_bind, val_pure, val_via] using k⟩
  have hb : 0 ≤ b q d h n := (Env.pr_nonneg _ _).trans (one W.μ.support_nonempty.some)
  rw [Opener.missed, Env.Pr, Scheme.wide, ← law_assoc, law_world]
  refine ENNReal.toReal_le_of_le_ofReal hb ?_
  rw [← mean_ind_true, mean_bind]
  refine mean_le _ fun ω _ => (mean_ind_true _).trans_le ((ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hb).2 (le_of_eq_of_le ?_ (one ω)))
  refine congrArg (fun p : PMF Prop => (p True).toReal) (Normal.mix_eq (Normal.tabled_beside hE _) fun g => ?_)
  rw [via_bind, via_bind, Math.fixed_seq, Math.fixed_seq]
  congr 1; funext l
  rw [via_anyOf, via_anyOf, fixed_eq_val g (plain_own (plain_anyOf _ fun _ => pt ..)), val_own, propext (val_anyOf ..)]
  refine Math.fixed_anyOf g _ _ l fun x _ => ?_
  have e : fixed g (((up (up (S.inst x.1).prog) : S.Wide RG _).via assoc).via (Math.fill (W.g ω))) = .pure ((S.inst x.1).val ω) := by
    rw [← (S.inst x.1).runs, up, up, via_via, via_via, via_via]
    exact Math.fixed_via g _ _ (fun _ => rfl) _
  have o {α} (p : Prog S.Z S.RZ α) : (((own p : S.Wide RG α).via assoc).via (Math.fill (W.g ω))) = own p := by
    simp only [own, via_via, via_call]; rfl
  rw [Opener.misses, Scheme.full, bind_map_left, via_bind, via_bind, Math.fixed_seq, e, PMF.pure_bind, ← val_own g, ← fixed_eq_val g (plain_own (pt ..))]
  simp only [via_bind, o, via_pure, test]
  simp only [own, via_bind, via_pure]
theorem extractBy_plain {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z St Wt Ky : Type} {V : Z → Type} {O : Ops R Z V} (H : O.Small) (U : Outer R St Wt Ky) :
    (∀ c, NoDraw (invertCom O c)) ∧ ∀ s π, NoDraw (extractBy O U s π) ∧ Law.Calls Sum.isLeft (extractBy O U s π) (nv S R) ∧
      Law.Calls Sum.isRight (extractBy O U s π) S.width := by
  have lv := le_nv S R
  have tp (σ) (e : (Σ i, Idx (S.n i)) → S.Seed) := (Brief.allD fun x : Σ i, Idx (S.n i) => H.leaf σ x.1 x.2 (e x)).mono (b := S.width)
    (by rw [card_leaves, mul_one]; rfl)
  have fo (s σ f m) := (H.first s σ f m).bind fun h => H.one h
  have l {α} {p : Prog Z V α} {n} (h : Brief p n) : Law.Calls Sum.isLeft (up p : Prog _ (Two V fun _ : Inverse O => S.Seed) α) n :=
    Owned.calls_up (o := Qrom.all) (fun _ => rfl) (lawCalls_of_all h.2)
  have r {α} (p : Prog Z V α) : Law.Calls Sum.isRight (up p : Prog _ (Two V fun _ : Inverse O => S.Seed) α) 0 :=
    Owned.calls_up (fun _ => rfl) (Owned.calls_none p)
  refine ⟨fun c => noDraw_map _ (noDraw_all fun _ => (H.leaf ..).1), fun s π => ⟨?_, ?_, ?_⟩⟩
  · refine noDraw_bind (plain_up (H.salt ..).1) fun σ => noDraw_bind (plain_up (H.recover ..).1) fun y => ?_
    cases y
    exacts [trivial, noDraw_bind (noDraw_allD fun _ _ => trivial) fun _ => noDraw_bind (plain_up (tp ..).1) fun _ =>
      noDraw_bind (plain_up (fo ..).1) fun _ => trivial]
  · refine lawCalls_mono (lawCalls_bind (l (H.salt ..)) fun σ => lawCalls_bind (b := S.width + 2) (l (H.recover ..)) fun y => ?_) (by omega)
    cases y
    exacts [trivial, lawCalls_mono (lawCalls_bind (lawCalls_of (calls_allD (a := 0) fun _ => .call_zero rfl 0)) fun _ =>
      lawCalls_bind (l (tp ..)) fun _ => lawCalls_bind (b := 0) (l (fo ..)) fun _ => trivial) (by omega)]
  · refine lawCalls_mono (lawCalls_bind (r _) fun σ => lawCalls_bind (b := S.width) (r _) fun y => ?_) (by omega)
    cases y
    exacts [trivial, lawCalls_mono (lawCalls_bind (lawCalls_of (calls_allD (a := 1) fun _ => ⟨le_rfl, fun _ => trivial⟩)) fun _ =>
      lawCalls_bind (r _) fun _ => lawCalls_bind (b := 0) (r _) fun _ => trivial) (by rw [card_leaves, mul_one]; rfl)]
set_option exponentiation.threshold 600 in
/-- One tree with a hashed salt, at the page's sizes. The verifier reads the proof through `pre`. -/
theorem whole_opens (F : Whole) (hs : F.sa = .hashed) (m0 : F.R.more = 0) (D : F.R.Doom 0) (inj : Injective F.G.lift) (gr : F.R.Graded (F.dm + 1))
    (bo : F.R.Boolean) (ro : roundErr F.S F.z (Fintype.card F.G.Chal) 0 ≤ 3 / 2 ^ 128) (seed : Fintype.card F.Seed = 2 ^ 128)
    (com : Fintype.card F.Com = 2 ^ 256) (salt : Fintype.card F.z.Salt = 2 ^ 256) (dig : Fintype.card F.z.D = 2 ^ 256)
    {St Wt Ky α G : Type} {U : Outer (S := F.S) F.R St Wt Ky} (r : U.Reads D) (pre : Vole.Proof F.ops → Vole.Proof F.ops)
    (x : (c : _ ⊕ Inverse F.ops) → Prog _ Pt.Ans (Two Pt.Ans (fun _ => F.S.Seed) c)) (x₁ : ∀ z, x (.inl z) = call z) (x₂ : ∀ c, x (.inr c) = invertCom F.ops c)
    {RG : G → Type} {E : Env G RG} {B : Prog _ (Two RG Pt.Ans) α} (list : α → List (St × Vole.Proof F.ops)) {q d h n}
    {fin : α → Prog _ Pt.Ans Prop} (t : Tabled E Qrom.all) (c : Counted Qrom.all Sum.isRight 1 q d h B)
    (sh : Leaves (fun x => (list x).length ≤ n) B) (pf : ∀ x, NoDraw (fin x))
    (a : ∀ g l, val g (fin l) → ∃ y ∈ list l, val g ((F.system U).verify y.1 (pre y.2)) = true ∧
      ¬ ∃ w ∈ val (fun c => val g (x c)) (extractBy F.ops U y.1 (pre y.2)), U.rel y.1 w) :
    (Core.beside E (.random Pt.law)).Pr (B >>= fun x => own (fin x)) ≤ openErr (nv F.S F.R) q d h n := by
  have inv (g) : (fun c => val g (x c)) = inverted F.ops g := funext fun | .inl _ => by rw [x₁]; rfl | .inr _ => by rw [x₂]; rfl
  simp only [inv] at a
  clear inv x₁ x₂ x
  have small := F.small
  have w := work_nonneg q d (h + n * nv F.S F.R + 1)
  cases F
  dsimp only at hs
  subst hs
  refine (opens_le small inj gr bo r (M := 2 ^ 256) (by positivity) (by rw [salt]; norm_num) (by erw [dig]; norm_num) t
    (fun x => (list x).map fun y => (y.1, pre y.2)) c (by simpa only [List.length_map] using sh) pf fun g x k => ?_).trans ?_
  · obtain ⟨y, hy, acc, no⟩ := a g x k
    refine ⟨_, List.mem_map_of_mem hy, ?_⟩
    change val g (if _ then _ else _) = true at acc
    split_ifs at acc with f
    exacts [⟨f, acc, no⟩, nomatch acc]
  · rw [leafErr]; erw [seed, com, m0]
    simp only [openErr, soundErr]; push_cast
    refine add_le_add (le_of_eq (by norm_num; ring)) ?_
    unfold Select.chainBound; gcongr
theorem wiredOpens : WiredOpens := by
  intro S X M _ W₀ h
  have pl := extractBy_plain (S.whole X M).small (S.outer X M)
  have op : (S.opener X M W₀).Plain (S.nv X M) (leafCount S.G) :=
    ⟨pl.1, fun _ _ => (pl.2 ..).1, fun _ _ => (pl.2 ..).2.1, fun _ _ => (pl.2 ..).2.2⟩
  exact ⟨op, extracts_of _ (fun _ π => (Brief.ite ((S.whole X M).small.verify _ π) (.pure _ _)).1) op fun G RG E B list q d n m fin t c sh pf a =>
    whole_opens (S.whole X M) rfl rfl (S.doom X M) h.exact.inj (S.graded X M) (S.boolean X M) (S.round_le X M h) h.seed h.com h.salt h.digest
      (S.reads X M h.basis) id (S.opener X M W₀).expand (fun _ => rfl) (fun _ => rfl) list t c sh pf a⟩
end Vrf.Ring.Opened
