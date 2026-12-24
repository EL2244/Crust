import Vrf.Nizk.Proof.DigestsTurn
import Vrf.Vole.Proof.Val
/-! # Two-step hashes: the bounds of a system carry over, up to a clash of digests -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
open scoped ENNReal
variable {G S W Z P K α β σ τ : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop}
theorem Twin.eq {Q : Type} {R : Q → Type} {p p' : Prog Q R α} (h : Twin Eq p p') : p = p' := by
  induction h with
  | ret t => rw [t]
  | draw q _ ih => exact congrArg _ (funext ih)
  | ask x _ ih => exact congrArg _ (funext ih)
namespace Digests
variable {δ : Digests V} (Γ : System rel V P K) (own : S → δ.Mark → Prop) {same : S → S → Prop} (Good : S → Prop) {a : ℕ}
def guardAsk {Y : Type} {U : Y → Type} : (c : Ask G Y S W) → Asker RG U S W P (c.Reply RG U P)
  | .prove s w => if Good s then call (Ask.prove s w) else pure none
  | c => call c
def mixAsk : (c : Ask G δ.Pt S W) → List (S × W) → δ.Game RG S P W (c.Reply RG δ.Ans P × List (S × W))
  | .other g, L => (·, L) <$> call (R := Mix.Reply RG V δ.Ans W) (.other g)
  | .hash y, L => (·, L) <$> call (R := Mix.Reply RG V δ.Ans W) (.right y)
  | .prove s w, L => if Good s then if Γ.Admits L s w then (·, (s, w) :: L) <$> left (Γ.prove s w) else pure (none, L) else pure (none, L)
def askHost (H : δ.A → δ.D) : (c : Ask G δ.Pt S W) → List δ.A → Asker (Two RG δ.OutV) V S W P (c.Reply RG δ.Ans P × List δ.A)
  | .other g, l => (·, l) <$> call (Ask.other (Sum.inl g))
  | .hash y, l => turn own Good H (fun z => call (Ask.hash z)) (fun o => call (Ask.other (Sum.inr o))) y l
  | .prove s w, l => (·, l) <$> guardAsk Good (.prove s w)
def asker (H : δ.A → δ.D) (B : Asker RG δ.Ans S W P α) : Asker (Two RG δ.OutV) V S W P α := Prod.fst <$> B.serve (askHost own Good H) []
def improperAsk {Y : Type} : Ask G Y S W → Bool | .prove s _ => decide (¬ Good s) | _ => false
variable {Γ own Good}
theorem asker_fits (H) {B : Asker RG δ.Ans S W P α} {q n} (f : B.Fits q n) : (asker own Good H B).Fits q n := by
  refine Asker.Fits.map ⟨one_mul q ▸ calls_serve_one (fun c k => ?_) f.1 _, one_mul n ▸ calls_serve_one (fun c k => ?_) f.2 _⟩ _ <;>
    rcases c with g | y | ⟨s, w⟩
  iterate 2
    · exact ⟨by simp, fun _ => trivial⟩
    · unfold askHost; apply turn_calls <;> exact fun _ => ⟨by simp, fun _ => trivial⟩
    · simp only [askHost, guardAsk]; split
      exacts [⟨by simp, fun _ => trivial⟩, trivial]
theorem real_translate (H) (B : Asker RG δ.Ans S W P α) : Twin (fun r r' => r = r'.1.1) (Γ.real (asker own Good H B))
    ((B.serve (mixAsk Γ Good) []).serve (translate (allowed own Good) Γ.extract H) ⟨[], [], [], []⟩) := by
  rw [System.real, asker, serve_map, serve_serve_pair, serve_serve_pair, Functor.map_map, Functor.map_map]
  refine (Twin.serve (Rel := fun (v : List δ.A × List (S × W)) (u : List (S × W) × δ.Desk) => v.2 = u.1 ∧ u.2.K = v.1)
    (fun c ⟨k, L⟩ ⟨L', s⟩ e => ?_) B ⟨rfl, rfl⟩).map fun _ _ e => e.1
  obtain ⟨rfl, rfl⟩ : L = L' ∧ s.K = k := e
  rcases c with g | (x | ⟨b, d⟩ | y) | ⟨x, w⟩
  · exact .maps (call _) fun _ => ⟨rfl, rfl, rfl⟩
  · exact .ret ⟨rfl, rfl, rfl⟩
  · simp only [askHost, turn, mixAsk, serve_map, serve_call, translate]
    cases find _ <;> exact .maps (call _) fun _ => ⟨rfl, rfl, rfl⟩
  · exact .maps (call _) fun _ => ⟨rfl, rfl, rfl⟩
  · simp only [askHost, guardAsk, mixAsk]
    split
    · simp only [serve_call, serve_map, System.realHost]
      split
      · rw [show Nizk.own (Γ.prove x w) = Prod.fst <$> Nizk.own (record (Γ.prove x w) s.L) by rw [← own_map, record_fst]]
        simp only [serve_map, Functor.map_map]
        exact (left_translate _ _ H _ s).map fun r r' e => ⟨e.1, rfl, e.2.2⟩
      · exact .ret ⟨rfl, rfl, rfl⟩
    · exact .ret ⟨rfl, rfl, rfl⟩
variable (l : Γ.Local δ own same Good a)
include l
theorem admits {L : List (S × W)} (h : ∀ x ∈ L, Good x.1) {s} (g : Good s) (w) : (Γ.digested δ own same).Admits L s w ↔ Γ.Admits L s w :=
  and_congr_right' (forall_congr' fun _ => forall₂_congr fun x i => imp_congr_left (l.same _ _ (h x i) g))
theorem real_direct (B : Asker RG δ.Ans S W P α) : Twin (fun r r' => r = r'.1.1) ((Γ.digested δ own same).real (B.via (guardAsk Good)))
    ((B.serve (mixAsk Γ Good) []).serve (direct own Γ.extract) []) := by
  rw [System.real, serve_via, serve_serve_pair]
  refine (Twin.serve (Rel := fun L (u : List (S × W) × Log δ.Ans) => L = u.1 ∧ ∀ x ∈ L, Good x.1)
    (fun c L ⟨L', T⟩ e => ?_) B (s := []) (t := ([], [])) ⟨rfl, fun _ h => (List.not_mem_nil h).elim⟩).map fun _ _ e => e.1
  obtain ⟨rfl, e⟩ : L = L' ∧ _ := e
  rcases c with g | y | ⟨x, w⟩
  · exact .maps (call _) fun _ => ⟨rfl, rfl, e⟩
  · exact .maps (call _) fun _ => ⟨rfl, rfl, e⟩
  · simp only [guardAsk, mixAsk]
    split
    · rename_i g
      simp only [serve_call, System.realHost, admits l e g]
      split
      · rw [show (Γ.digested δ own same).prove x w = Prod.fst <$> record ((Γ.prove x w).via δ.run) T from (record_fst ..).symm]
        simp only [serve_map, own_map, Functor.map_map, left_direct]
        exact .maps _ fun _ => ⟨rfl, rfl, List.forall_mem_cons.2 ⟨g, e⟩⟩
      · exact .ret ⟨rfl, rfl, e⟩
    · exact .ret ⟨rfl, rfl, e⟩
theorem trier_orGuessed (H) (B : Asker RG δ.Ans S W P Prop) :
    trier own Good H ((Γ.digested δ own same).orGuessed (B.via (guardAsk Good))) = Γ.orGuessed (asker own Good H B) := by
  simp only [trier, asker, System.orGuessed, System.forget, serve_seq, serve_map, serve_via, serve_serve_pair, _root_.map_bind,
    bind_map_left, serve_call, tryHost, serve_pure, map_pure]
  refine Twin.eq ((Twin.serve (Rel := fun (u : List (S × W) × List δ.A) (v : List δ.A × List (S × W)) => u = v.swap ∧ ∀ x ∈ u.1, Good x.1)
    (fun c _ ⟨k, L⟩ e => ?_) B (s := ([], [])) (t := ([], [])) ⟨rfl, fun _ h => (List.not_mem_nil h).elim⟩).bind fun r r' e => ?_)
  · obtain ⟨rfl, e⟩ := e
    rcases c with g | (x | ⟨b, d⟩ | y) | ⟨x, w⟩
    · exact .maps (call _) fun _ => ⟨rfl, rfl, e⟩
    · exact .ret ⟨rfl, rfl, e⟩
    · simp only [guardAsk, askHost, tryHost, turn, serve_map, serve_call, System.forgetHost, Prod.swap]
      cases find _ <;> exact .maps (call _) fun _ => ⟨rfl, rfl, e⟩
    · exact .maps (call _) fun _ => ⟨rfl, rfl, e⟩
    · simp only [guardAsk, askHost]
      split
      · rename_i g
        simp only [serve_call, serve_map, System.forgetHost, Prod.swap]
        by_cases h : Γ.Admits L x w <;> simp only [admits l (L := L) e g, h, ↓reduceIte]
        · simp only [serve_map, serve_call, tryHost, guard, if_pos g]
          exact .maps (call _) fun _ => ⟨rfl, rfl, List.forall_mem_cons.2 ⟨g, e⟩⟩
        · exact .ret ⟨rfl, rfl, e⟩
      · exact .ret ⟨rfl, rfl, e⟩
  · rw [e.1, e.2.1]; exact .refl _

variable (E : Env G RG) {ν : (z : Z) → PMF (V z)} (hν : ∀ τ, (ν (δ.ι.e τ)).map (δ.ι.m τ) = unif _)
  [Fintype δ.A] (pos : δ.A → ℕ) (hpos : ∀ b p j, pos (δ.parts b p j) = j.val) {κ : ℕ} (hκ : ∀ b, δ.k b ≤ κ)
include hν hpos hκ
theorem real_le {B : Asker RG δ.Ans S W P Prop} {q n} (f : B.Fits q n) :
    (rom E (δ.law ν)).law ((Γ.digested δ own same).real (B.via (guardAsk Good))) True ≤
      mean (unif (δ.A → δ.D)) (fun H => (rom (rom E outLaw) ν).law (Γ.real (asker own Good H B)) True) +
      ((q + κ * (a * n)) ^ 2 : ℕ) * (Fintype.card δ.D : ℝ≥0∞)⁻¹ := by
  have step : ∀ {o : Mix G Z δ.Pt S P → Bool} (c : Ask G δ.Pt S W) (L) {n}, (∀ g, o (.other g) = false) →
      (∀ y, c = .hash y → (o (.right y)).toNat ≤ n) →
      (∀ s w, Good s → c = .prove s w → Law.Calls (fun z => o (.left z)) (Γ.prove s w) n) →
      Law.Calls o (mixAsk (RG := RG) Γ Good c L) n := fun c L n h0 h1 h2 => by
    rcases c with g | y | ⟨s, w⟩
    · exact Law.calls_map.2 (Hop.calls_call _ (by simp [h0]))
    · exact Law.calls_map.2 (Hop.calls_call _ (h1 _ rfl))
    · simp only [mixAsk]; split_ifs with g
      exacts [Law.calls_map.2 (calls_left (h2 s w g rfl)), trivial, trivial]
  refine le_trans ?_ ((core Γ.extract E hν l.inj (fun s _ => l.extract s) pos hpos hκ (Prod.fst <$> B.serve (mixAsk Γ Good) [])
    (n := q) (m := a * n) ?_ ?_ ?_).trans (add_le_add_left (mean_mono _ fun H _ => ?_) _))
  · simp only [serve_map, Functor.map_map]
    exact (congrArg (fun p => (rom E (δ.law ν)).law p True) (id_map _).symm).trans_le
      (Twin.law_eq (real_direct l B) _ fun r r' e h => e ▸ h)
  · refine Law.calls_map.2 ((one_mul q) ▸ calls_serve_one (fun c t => step c t (fun _ => rfl) ?_ ?_) f.1 _)
    · rintro y rfl; exact le_rfl
    · rintro s w - rfl; exact calls_none _
  · refine Law.calls_map.2 (calls_serve_one (fun c t => step c t (fun _ => rfl) ?_ ?_) f.2 _)
    · rintro y rfl; exact Nat.zero_le _
    · rintro s w - rfl; exact Law.calls_mono (l.prove s w).2 (by simp)
  · exact Law.calls_map.2 (calls_serve_zero (fun c t => step c t (fun _ => rfl) (fun _ _ => le_rfl)
      fun s w h _ => calls_off h (l.prove s w)) _ _)
  · simp only [serve_map, Functor.map_map]
    exact (Twin.law_eq (B := id) (Twin.flip (real_translate H B)) _ fun r r' e h => e ▸ h).trans_eq
      (congrArg (fun p => (rom (rom E outLaw) ν).law p True) (id_map _))
omit l hν hpos hκ in
theorem pr_le_avg {Ω : Type} [Fintype Ω] [Nonempty Ω] {x : ℝ≥0∞} {y : Ω → ℝ≥0∞} {n d : ℕ} (hy : ∀ ω, y ω ≤ 1) (hd : d ≠ 0)
    (h : x ≤ mean (unif Ω) y + n * (d : ℝ≥0∞)⁻¹) : x.toReal ≤ (∑ ω, (y ω).toReal) / Fintype.card Ω + n / d := by
  have ne : ∀ ω, y ω ≠ ⊤ := fun ω => ne_top_of_le_ne_top ENNReal.one_ne_top (hy ω)
  have m : mean (unif Ω) y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ hy)
  have b : (n * (d : ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simpa using hd)
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m, b⟩) h).trans_eq ?_
  rw [ENNReal.toReal_add m b, mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => ne _]
  simp [div_eq_mul_inv]
omit l hν hpos hκ in
theorem avg_le {Ω : Type} [Fintype Ω] [Nonempty Ω] {y : Ω → ℝ} {e : ℝ} (h : ∀ ω, y ω ≤ e) : (∑ ω, y ω) / Fintype.card Ω ≤ e := by
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  exact (Finset.sum_le_sum fun ω _ => h ω).trans_eq (by simp [mul_comm])
/-- **Extraction.** -/
theorem simExt_le {ε} (h : Γ.Extracts ν ε) {X : Trier RG δ.Ans S W P K α} {q n m} (f : X.Fits q n m)
    (g : Law.Calls (improper Good) X 0) : (Γ.digested δ own same).simExt (rom E (δ.law ν)) X ≤
      ε q n m + (q + κ * (a * (n + m))) ^ 2 / Fintype.card δ.D := by
  have := pr_le_avg (fun _ => PMF.coe_le_one ..) Fintype.card_ne_zero (ideal_le l E hν pos hpos hκ (fun _ b => b) f g)
  push_cast at this
  exact this.trans (add_le_add_left (avg_le fun H => h _ _ _ _ _ q n m (trier_fits H f)) _)
/-- **Hiding.** -/
theorem slack_le {ε} (h : Γ.Hides ν ε) {B : Asker RG δ.Ans S W P Prop} {q n} (f : B.Fits q n)
    (g : Law.Calls (improperAsk Good) B 0) : (Γ.digested δ own same).slack (rom E (δ.law ν)) B ≤
      ε q n + 2 * ((q + κ * (a * n)) ^ 2 / Fintype.card δ.D) := by
  have s : (B.via (guardAsk Good)).Same B := same_via_off (fun c h => by cases c <;> simp_all [improperAsk, guardAsk]) g
  have f' : Asker.Fits (B.via (guardAsk Good)) q n := by
    constructor <;> [refine calls_via_one (fun c => ?_) f.1; refine calls_via_one (fun c => ?_) f.2] <;>
      rcases c with _ | _ | _ <;> simp only [guardAsk] <;> (try split) <;> first | exact ⟨by simp, fun _ => trivial⟩ | trivial
  have g' : Law.Calls (improper Good) ((Γ.digested δ own same).orGuessed (B.via (guardAsk Good))) 0 := by
    refine Hop.calls_le (n := 0) (m := 0) ?_ (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl
    rw [System.forget, serve_via]
    refine calls_serve_zero (fun c L => ?_) _ _
    rcases c with _ | _ | _
    iterate 2 exact ⟨le_rfl, fun _ => trivial⟩
    simp only [guardAsk]; split
    · simp only [serve_call, System.forgetHost]; split
      exacts [⟨by simp [improper, *], fun _ => trivial⟩, trivial]
    · trivial
  have r := pr_le_avg (fun _ => PMF.coe_le_one ..) Fintype.card_ne_zero (real_le l E hν pos hpos hκ f)
  have i := pr_le_avg (fun _ => PMF.coe_le_one ..) Fintype.card_ne_zero
    (ideal_le l E hν pos hpos hκ (fun b _ => ¬ b) (System.orGuessed_fits _ f') g')
  have e : ∀ {Q R σ} (E : Env Q R) (p : Prog Q R (Prop × σ)), (E.law ((fun r => ¬ r.1) <$> p) True).toReal = 1 - E.Pr (Prod.fst <$> p) :=
    fun E p => by rw [← E.pr_not, Functor.map_map]; rfl
  simp only [e, trier_orGuessed l, Finset.sum_sub_distrib, sub_div] at i
  have k := avg_le (y := fun H => Γ.slack (rom (rom E outLaw) ν) (asker own Good H B)) fun H => h _ _ _ _ q n (asker_fits H f)
  simp only [System.slack, Finset.sum_sub_distrib, sub_div] at k
  have one : (∑ _H : δ.A → δ.D, (1 : ℝ)) / Fintype.card (δ.A → δ.D) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_one, div_self (by exact_mod_cast Fintype.card_ne_zero)]
  rw [System.slack, System.real, ← ((s.serve _ _).map _).pr, System.ideal, System.orGuessed, System.forget,
    ← ((((s.serve _ _).left _).serve _ _).map _).pr]
  push_cast at r i
  simp only [one, add_zero] at i
  unfold Env.Pr System.real System.ideal System.orGuessed System.forget at *
  linarith
omit hν hpos [Fintype δ.A] in
theorem calls_run {p : Prog Z V α} {n} (c : Law.Calls (fun _ => true) p n) (c' : Law.Calls δ.marked p a) :
    Law.Calls (fun _ => true) (p.via δ.run) (n + κ * a) := by
  have := calls_serve (Finset.univ : Finset Bool) (fun b z => if b then true else δ.marked z) (fun b => if b then 1 else κ)
    (o' := fun _ => true) (h := fun z (s : Unit) => (·, s) <$> δ.run z) (p := p) (m := fun b => if b then n else a) (fun z _ => by
      refine Law.calls_map.2 ?_
      induction z using δ.ι.cases with
      | h τ =>
        rw [run_e]
        exact Law.calls_map.2 (Hop.calls_le (Hop.calls_each fun _ => Hop.calls_one _) (fun _ => Hop.calls_one _)
          (by have := hκ τ.1; simp [marked_e]; omega))
      | h' y => rw [run_rest]; exact Hop.calls_call _ (by simp)) (by rintro (_ | _) - <;> assumption) ()
  rwa [serve_still, Law.calls_map, Fintype.sum_bool, if_pos rfl, if_pos rfl, one_mul] at this
omit hν hpos [Fintype δ.A] in
theorem lawful {t np nv ns} (h : Γ.Lawful t np nv ns) (r : ∀ s, same s s) :
    (Γ.digested δ own same).Lawful t (np + κ * a) (nv + κ * a) (ns + κ * a) where
  refl := r
  start y := by rcases y with _ | _ | _ <;> first | rfl | exact h.start _
  plain s π := by
    have n : ∀ z, NoDraw (δ.run z) := fun z => by
      induction z using δ.ι.cases with
      | h τ => rw [run_e]; exact Vole.noDraw_map _ (Vole.noDraw_bind (Vole.noDraw_each fun _ => Vole.noDraw_call _) fun _ => Vole.noDraw_call _)
      | h' y => rw [run_rest]; exact Vole.noDraw_call _
    exact Vole.noDraw_via n (h.plain s π)
  guesses u := by rintro ⟨_ | _ | _, v⟩ <;> first | exact Nat.zero_le _ | exact h.guesses ..
  prove s w := calls_run l hκ (h.prove s w) (l.prove s w).2
  verify s π := calls_run l hκ (h.verify s π) (l.verify s π).2
  simulate s u := calls_run l hκ (h.simulate s u) (l.simulate s u).2
end Digests
end Vrf.Nizk
