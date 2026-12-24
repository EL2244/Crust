import Vrf.Nizk.Proof.DigestsIdeal
/-! # Two-step hashes: the reduction in the simulated world, and the counts -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
open scoped ENNReal
variable {G S W Z P K α β σ τ : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop}
namespace Digests
variable {δ : Digests V} {Γ : System rel V P K} {own : S → δ.Mark → Prop} {same : S → S → Prop} {Good : S → Prop} {a : ℕ}
def New (t : Γ.State) (u : Γ.State × δ.Desk) : Prop := t.sim = u.1.sim ∧ t.log = u.2.L ∧ t.simulated = u.1.simulated ∧
  ∀ x, t.asked.flatMap (Γ.guess x) = u.1.asked.flatMap (Γ.guess x)
theorem query_translate (H) (z : Z) (t : Γ.State) (u : Γ.State × δ.Desk) {k x} (e : New t u ∧ u.2.K = k ∧ t.simulated = x) :
    Twin (fun r r' => r.1 = r'.1 ∧ New r.2 r'.2 ∧ r'.2.2.K = k ∧ r.2.simulated = x)
    (Nizk.own (RG := Two RG δ.OutV) (Γ.query true z t))
    ((fun r => (r.1.1, r.1.2, r.2)) <$> (mixQuery Γ z (call (R := Mix.Reply RG V δ.Ans W) (.left z)) u.1).serve
      (translate (allowed own Good) Γ.extract H) u.2) := by
  obtain ⟨⟨e1, e2, e3, e4⟩, e5⟩ := e
  simp only [System.query, mixQuery, serve_map, e1]
  cases Γ.set u.1.sim z with
  | some v => exact .ret ⟨rfl, ⟨rfl, e2, e3, fun x => congrArg (_ ++ ·) (e4 x)⟩, e5⟩
  | none => exact .maps (call _) fun v => ⟨rfl, ⟨rfl, congrArg _ e2, e3, fun x => congrArg (_ ++ ·) (e4 x)⟩, e5⟩
variable (l : Γ.Local δ own same Good a)
include l
theorem ideal_translate (H) (X : Trier RG δ.Ans S W P K α) : Twin (fun r r' => r.1 = r'.1.1 ∧ (r.2.failed ↔ r'.1.2.failed))
    (Γ.ideal true (trier own Good H X))
    ((X.serve (mixTry Γ Good) Γ.first).serve (translate (allowed own Good) Γ.extract H) ⟨[], [], [], []⟩) := by
  rw [System.ideal, trier, serve_map, serve_serve_pair, serve_serve_pair, Functor.map_map]
  refine (Twin.serve (Rel := fun (v : List δ.A × Γ.State) (u : Γ.State × δ.Desk) => New v.2 u ∧ u.2.K = v.1 ∧
    (v.2.failed ↔ u.1.failed)) (fun c ⟨k, t⟩ ⟨t', s⟩ e => ?_) X ⟨⟨rfl, rfl, rfl, fun _ => rfl⟩, rfl, .rfl⟩).map fun _ _ e => ⟨e.1, e.2.2.2⟩
  obtain ⟨⟨e1, e2, e3, e4⟩, rfl, e6⟩ : New t (t', s) ∧ s.K = k ∧ _ := e
  dsimp only at e1 e2 e3 e4 e6
  rcases c with g | (x | ⟨b, d⟩ | y) | x | ⟨x, π⟩ | _
  · exact .maps (call _) fun _ => ⟨rfl, ⟨e1, e2, e3, e4⟩, rfl, e6⟩
  · exact .ret ⟨rfl, ⟨e1, e2, e3, e4⟩, rfl, e6⟩
  · simp only [tryHost, turn, mixTry, serve_map, serve_call, translate]
    cases find _ with
    | none => exact .maps (call _) fun _ => ⟨rfl, ⟨e1, e2, e3, e4⟩, rfl, e6⟩
    | some p =>
      simp only [Option.elim, serve_map, serve_call, System.idealHost, System.query, l.unset]
      exact .maps (call _) fun v => ⟨rfl, ⟨e1, congrArg _ e2, e3, fun x => (congrArg (· ++ _) (l.unguessed x _ _)).trans (e4 x)⟩, rfl, e6⟩
  · simp only [tryHost, turn, mixTry, mixQuery, serve_map, serve_call, System.idealHost, System.query, e1]
    cases Γ.set t'.sim y.1 with
    | some v => exact .ret ⟨rfl, ⟨rfl, e2, e3, fun x => congrArg (_ ++ ·) (e4 x)⟩, rfl, e6⟩
    | none => exact .maps (call _) fun v => ⟨rfl, ⟨rfl, congrArg _ e2, e3, fun x => congrArg (_ ++ ·) (e4 x)⟩, rfl, e6⟩
  · simp only [tryHost, guard, mixTry]
    split
    · simp only [serve_call, System.idealHost, serve_map, Functor.map_map, e1, e2]
      exact (left_translate _ _ H _ s).map fun r r' e => ⟨congrArg Prod.fst e.1, ⟨congrArg Prod.snd e.1, e.2.1, congrArg (x :: ·) e3, e4⟩, e.2.2, e6⟩
    · exact .ret ⟨rfl, ⟨e1, e2, e3, e4⟩, rfl, e6⟩
  · simp only [tryHost, guard, mixTry]
    split
    · simp only [serve_call, System.idealHost, serve_seq, serve_map, serve_pure, serve_serve_pair, translate, pure_bind, _root_.map_bind,
        map_pure, bind_map_left, bind_pure_comp, Functor.map_map, own_serve]
      refine (Twin.serve (Rel := fun v (u : Γ.State × δ.Desk) => New v u ∧ u.2.K = s.K ∧ v.simulated = t.simulated)
        (fun z t u e => query_translate H z t u e) _ ⟨⟨e1, e2, e3, e4⟩, rfl, rfl⟩).map fun r r' ⟨f1, f2, f3, f4⟩ => ?_
      refine ⟨by simp only [if_true, f1, f2.2.1], f2, f3, ?_⟩
      simp only [if_true, f1, f2.2.1, e6, e3]
    · exact .ret ⟨rfl, ⟨e1, e2, e3, e4⟩, rfl, e6⟩
  · exact .ret ⟨(e4 _).trans (by rw [e1]), ⟨e1, e2, e3, e4⟩, rfl, e6⟩

omit l
theorem calls_left {o : Mix G Z δ.Pt S P → Bool} {p : Prog Z V α} {n} (c : Law.Calls (fun z => o (.left z)) p n) :
    Law.Calls o (left p : δ.Game RG S P W α) n := calls_via_one (fun _ => Hop.calls_call _ le_rfl) c
theorem calls_mixQuery {o : Mix G Z δ.Pt S P → Bool} {z} {c : δ.Game RG S P W (V z)} {n} (h : Law.Calls o c n) (t) :
    Law.Calls o (mixQuery Γ z c t) n := by
  refine Law.calls_map.2 ?_
  cases Γ.set t.sim z
  exacts [h, trivial]
theorem calls_of_le {Q : Type} {R : Q → Type} {o o' : Q → Bool} (h : ∀ x, o x → o' x) {p : Prog Q R α} {n} (c : Law.Calls o' p n) :
    Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih =>
    have : (o x).toNat ≤ (o' x).toNat := by have := h x; cases e : o x <;> simp_all
    exact ⟨this.trans c.1, fun r => Law.calls_mono (ih r (c.2 r)) (by omega)⟩
theorem calls_off {s} (g : Good s) {p : Prog Z V α} (h : Within (own s) a p) :
    Law.Calls (fun z => off (G := G) (P := P) own Good (.left z)) p 0 :=
  calls_of_le (fun _ x => have ⟨τ, e, n⟩ := of_decide_eq_true x; decide_eq_true ⟨τ, e, fun o => n ⟨s, g, o⟩⟩) h.1
theorem calls_none (p : Prog Z V α) : Law.Calls (fun _ => false) p 0 := (Prog.Calls.none p 0).law
/-- The three counts for one step of the simulated world. -/
theorem calls_mixTry {o : Mix G Z δ.Pt S P → Bool} (c : Try G δ.Pt S P) (t) {n} (h0 : ∀ g, o (.other g) = false)
    (h1 : ∀ y, c = .hash y → (o (.right y)).toNat ≤ n)
    (h2 : ∀ s, Good s → c = .simulate s → ∀ u, Law.Calls (fun z => o (.left z)) (Γ.simulate s u) n)
    (h3 : ∀ s π, Good s → c = .check s π → Law.Calls (fun z => o (.left z)) (Γ.verify s π) n ∧ o (.read s π) = false) :
    Law.Calls o (mixTry (RG := RG) Γ Good c t) n := by
  rcases c with g | (x | ⟨b, d⟩ | y) | s | ⟨s, π⟩ | _
  · exact Law.calls_map.2 (Hop.calls_call _ (by simp [h0]))
  · exact Law.calls_map.2 (Hop.calls_call _ (h1 _ rfl))
  · exact Law.calls_map.2 (Hop.calls_call _ (h1 _ rfl))
  · exact calls_mixQuery (Hop.calls_call _ (h1 _ rfl)) _
  · simp only [mixTry]; split
    · exact Law.calls_map.2 (calls_left (h2 s ‹_› rfl _))
    · trivial
  · simp only [mixTry]; split
    · obtain ⟨x, y⟩ := h3 s π ‹_› rfl
      have := calls_serve_one (k := 1) (o' := o) (h := fun z => mixQuery Γ z (call (R := Mix.Reply RG V δ.Ans W) (.left z)))
        (fun z t => calls_mixQuery (Hop.calls_call _ (one_mul _).ge) t) x t
      exact Hop.calls_le (m := 0) this (fun _ => Hop.calls_le (n := 0) (m := 0) (Hop.calls_call _ (by simp [y])) (fun _ => trivial) le_rfl) (by simp)
    · trivial
  · trivial
theorem turn_calls {Q : Type} {R : Q → Type} {o : Q → Bool} {n} (H) {old : (z : Z) → Prog Q R (V z)} {spare}
    (h : ∀ z, Law.Calls o (old z) n) (h' : ∀ x, Law.Calls o (spare x) n) (y k) : Law.Calls o (turn own Good H old spare y k) n := by
  rcases y with _ | _ | _
  · trivial
  · refine Law.calls_map.2 ?_
    cases find _
    exacts [h' _, Law.calls_map.2 (h _)]
  · exact Law.calls_map.2 (h _)
theorem trier_fits (H) {X : Trier RG δ.Ans S W P K α} {q n m} (f : X.Fits q n m) : (trier own Good H X).Fits q n m := by
  refine (f.serve (fun c k => ?_) _).map _
  rcases c with g | y | s | ⟨s, π⟩ | _
  · exact (Trier.Fits.other _).map _
  · refine ⟨?_, ?_, ?_⟩ <;> unfold tryHost <;> apply turn_calls
    all_goals exact fun _ => ⟨by simp, fun _ => trivial⟩
  · simp only [tryHost, guard]; split
    exacts [(Trier.Fits.simulate _).map _, .pure _]
  · simp only [tryHost, guard]; split
    exacts [(Trier.Fits.check ..).map _, .pure _]
  · exact Trier.Fits.guesses.map _

def improper (Good : S → Prop) {Y : Type} : Try G Y S P → Bool | .simulate s | .check s _ => decide (¬ Good s) | _ => false
variable (E : Env G RG) {ν : (z : Z) → PMF (V z)} (hν : ∀ τ, (ν (δ.ι.e τ)).map (δ.ι.m τ) = unif _)
  [Fintype δ.A] (pos : δ.A → ℕ) (hpos : ∀ b p j, pos (δ.parts b p j) = j.val) {κ : ℕ} (hκ : ∀ b, δ.k b ≤ κ)
theorem Twin.law_eq {Q : Type} {R : Q → Type} {T : α → β → Prop} {p : Prog Q R α} {p' : Prog Q R β} (h : Twin T p p') (E : Env Q R)
    {A : α → Prop} {B : β → Prop} (k : ∀ a b, T a b → A a → B b) : E.law (A <$> p) True ≤ E.law (B <$> p') True := by
  rw [← Env.ofReal_pr, ← Env.ofReal_pr]; exact ENNReal.ofReal_le_ofReal (h.pr E k)
theorem Twin.flip {Q : Type} {R : Q → Type} {T : α → β → Prop} {p : Prog Q R α} {p' : Prog Q R β} (h : Twin T p p') :
    Twin (fun b a => T a b) p' p := by
  induction h with
  | ret t => exact .ret t
  | draw q _ ih => exact .draw q ih
  | ask x _ ih => exact .ask x ih
include l hν hpos hκ
theorem ideal_le (Φ : α → Prop → Prop) {X : Trier RG δ.Ans S W P K α} {q n m} (f : X.Fits q n m) (g : Law.Calls (improper Good) X 0) :
    (rom E (δ.law ν)).law ((fun r => Φ r.1 r.2.failed) <$> (Γ.digested δ own same).ideal true X) True ≤
      mean (unif (δ.A → δ.D)) (fun H => (rom (rom E outLaw) ν).law ((fun r => Φ r.1 r.2.failed) <$> Γ.ideal true (trier own Good H X)) True) +
      ((q + κ * (a * (n + m))) ^ 2 : ℕ) * (Fintype.card δ.D : ℝ≥0∞)⁻¹ := by
  have s : (X.via (guard Good)).Same X := same_via_off (fun c h => by cases c <;> simp_all [improper, guard]) g
  rw [System.ideal, ← ((s.serve _ _).map _).env_law]
  let M : δ.Game RG S P W Prop := (fun r => Φ r.1 r.2.failed) <$> X.serve (mixTry Γ Good) Γ.first
  refine le_trans ?_ ((core Γ.extract E hν l.inj (fun s _ => l.extract s) pos hpos hκ M (n := q) (m := a * (n + m)) ?_ ?_ ?_).trans
    (add_le_add_left (mean_mono _ fun H _ => ?_) _))
  · simp only [M, serve_map, Functor.map_map]
    exact Twin.law_eq (ideal_direct l X) _ fun r r' e h => by rwa [← e.1, ← propext e.2]
  · refine Law.calls_map.2 ((one_mul q) ▸ calls_serve_one (fun c t => calls_mixTry c t (fun _ => rfl) ?_ ?_ ?_) f.1 _)
    · rintro y rfl; exact le_rfl
    · rintro s - rfl u; exact calls_none _
    · rintro s π - rfl; exact ⟨calls_none _, rfl⟩
  · refine Law.calls_map.2 (calls_serve_one (fun c t => calls_mixTry c t (fun _ => rfl) ?_ ?_ ?_) (calls_or f.2.1 f.2.2) _)
    · rintro y rfl; exact Nat.zero_le _
    · rintro s - rfl u; exact Law.calls_mono (l.simulate s u).2 (by simp)
    · rintro s π - rfl; exact ⟨Law.calls_mono (l.verify s π).2 (by simp), rfl⟩
  · refine Law.calls_map.2 (calls_serve_zero (fun c t => calls_mixTry c t (fun _ => rfl) (fun _ _ => le_rfl) ?_ ?_) _ _)
    · exact fun s h _ u => calls_off h (l.simulate s u)
    · exact fun s π h _ => ⟨calls_off h (l.verify s π), by simpa [off] using h⟩
  · simp only [M, serve_map, Functor.map_map]
    exact Twin.law_eq (Twin.flip (ideal_translate l H X)) _ fun r r' e h => by rwa [e.1, propext e.2]
end Digests
end Vrf.Nizk
