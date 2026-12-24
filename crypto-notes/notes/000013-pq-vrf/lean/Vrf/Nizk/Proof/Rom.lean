import Vrf.Nizk.Proof.Counts
/-! # Tools for proving the bounds of a named system -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
open scoped ENNReal
variable {G S W Z P K α β γ σ τ : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} {q n m : ℕ}
section General
variable {Q : Type} {R : Q → Type}
theorem calls_or {o o' : Q → Bool} {p : Prog Q R α} (h : Law.Calls o p n) (h' : Law.Calls o' p m) :
    Law.Calls (fun x => o x || o' x) p (n + m) := by
  induction p generalizing n m with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih =>
    have a := h.1; have b := h'.1
    refine ⟨?_, fun r => Law.calls_mono (ih r (h.2 r) (h'.2 r)) ?_⟩ <;> cases e : o x <;> cases e' : o' x <;> simp_all <;> omega
theorem coupled_maps {Rel : β → γ → Prop} (p : PMF α) {f : α → β} {g : α → γ} (h : ∀ a ∈ p.support, Rel (f a) (g a)) :
    Coupled Rel 1 0 (p.map f) (p.map g) := fun F F' _ e => by
  rw [mean_map, mean_map, one_mul, add_zero]; exact mean_mono p fun a ha => e _ _ (h a ha)
/-- Two hosts give equal answers until the second is in a bad state, up to `δ` for each call that `o` marks. The invariant
reads how many calls that `c` marks are left. -/
theorem run_bad {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : ℕ → σ → τ → Prop} {Bad : τ → Prop}
    {c o : Q → Bool} {δ : ℝ≥0∞} (stay : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (step : ∀ x s t k, (c x).toNat ≤ k → Inv k s t → Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Inv (k - (c x).toNat) r.2 r'.2)
      1 ((o x).toNat * δ) (h x s) (h' x t)) {p : Prog Q R α} {k : ℕ} (hc : Law.Calls c p k) (ho : Law.Calls o p n) {s : σ} {t : τ}
    (hs : Inv k s t) : Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1) 1 (n * δ) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing k n s t with
  | ret a => exact (Coupled.pure (.inr rfl)).mono (fun _ _ r => r) le_rfl zero_le
  | draw l f ih =>
    intro F F' h1 e
    simp only [lawWith, mean_bind, one_mul]
    rw [← mean_add_const]
    exact mean_mono l fun b hb => by simpa using ih b (hc b hb) (ho b hb) hs F F' h1 e
  | ask x f ih =>
    have := (step x s t k hc.1 hs).bind (Rel₂ := fun r r' => Bad r'.2 ∨ r.1 = r'.1) (k₂ := 1) (ε₂ := (n - (o x).toNat : ℕ) * δ)
      (f := fun r => lawWith h (f r.1) r.2) (f' := fun r => lawWith h' (f r.1) r.2) fun r r' e => by
        rcases e with b | ⟨e, i⟩
        · exact (Coupled.of_forall _ fun y hy _ => .inl (lawWith_inv stay _ b y hy)).mono (fun _ _ r => r) le_rfl zero_le
        · have := ih r.1 (hc.2 _) (ho.2 _) i
          rwa [e] at this ⊢
    exact this.mono (fun _ _ r => r) (by simp) (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' ho.1])
end General

variable (E : Env G RG) (ν : (z : Z) → PMF (V z))
/-- The answers of `rom`, on a pair of states. -/
def romAns : (c : G ⊕ Z) → E.σ × Tab V → PMF (Two RG V c × E.σ × Tab V) := (rom E ν).answer
theorem romAns_inl (g : G) (u : E.σ × Tab V) : romAns E ν (.inl g) u = (E.answer g u.1).map fun r => (r.1, (r.2, u.2)) := rfl
theorem romAns_inr (z : Z) (u : E.σ × Tab V) : romAns E ν (.inr z) u = (ro ν z u.2).map fun r => (r.1, (u.1, r.2)) := rfl
theorem lawWith_own (p : Prog Z V α) (u : E.σ × Tab V) :
    lawWith (romAns E ν) (own p) u = (lawWith (ro ν) p u.2).map fun r => (r.1, (u.1, r.2)) := by
  rw [own, lawWith_via]
  exact (lawWith_abs (h := ro ν) (h' := fun z t => lawWith (romAns E ν) (call (R := Two RG V) (Sum.inr z)) t) (fun T => ((u.1, T) : E.σ × Tab V)) 
    (fun z T => Eq.symm (lawWith_call (romAns E ν) (.inr z) (u.1, T))) p u.2).symm
theorem rom_law_true (p : World RG V Prop) : (rom E ν).law p True =
    mean E.start fun e => mean (lawWith (romAns E ν) p (e, fun _ => none)) fun r => ind r.1 :=
  (Env.law_true _ _).trans (mean_map _ _ _)
theorem rom_own (p : Prog Z V α) : (rom E ν).law (own p) = lazy ν p fun _ => none := by
  refine (PMF.bind_map ..).trans (Eq.trans (congrArg E.start.bind (funext fun e => ?_)) (PMF.bind_const ..))
  exact (congrArg _ (lawWith_own E ν p _)).trans ((PMF.map_comp ..).trans (lazy_eq_lawWith ..).symm)
/-- What a table holds stays in it. -/
theorem rom_keeps {z : Z} {v : V z} (p : World RG V α) {u : E.σ × Tab V} (h : u.2 z = some v) :
    ∀ r ∈ (lawWith (romAns E ν) p u).support, r.2.2 z = some v :=
  lawWith_inv (h := (romAns E ν)) (Inv := fun u : E.σ × Tab V => u.2 z = some v) (fun c u h r hr => by
    rcases c with g | y <;> obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    · exact h
    · show x.2 z = _
      rw [(mem_ro ν hx).1]
      by_cases e : z = y
      · subst e; rw [update_self, (mem_ro ν hx).2 v h]
      · rwa [update_of_ne e]) p h
/-- An event that needs a rare value in the table. -/
theorem rom_rare {B : (z : Z) → V z → Prop} {ε : ℝ} (h0 : 0 ≤ ε) (hB : ∀ z, mean (ν z) (fun v => ind (B z v)) ≤ .ofReal ε)
    {p : World RG V α} (hp : Law.Calls Sum.isRight p n) {A : α → Prop} (h : ∀ e, ∀ r ∈ (lawWith (romAns E ν) p
      (e, fun _ => none)).support, A r.1 → ∃ z v, r.2.2 z = some v ∧ B z v) : (rom E ν).Pr (A <$> p) ≤ n * ε := by
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [rom_law_true]
  refine mean_le _ fun e _ => ?_
  rw [mean_lawWith_map, ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast]
  refine (mean_ind_mono _ (h e)).trans ((mean_lawWith_le_calls (h := (romAns E ν)) (δ := .ofReal ε)
    (Ψ := fun u : E.σ × Tab V => ind (∃ z v, u.2 z = some v ∧ B z v)) (Inv := fun _ _ => True) (c := fun _ => false)
    (fun _ _ _ _ _ _ _ => trivial) (fun c u _ _ _ => ?_) hp (Prog.Calls.none p 0).law trivial).trans (by simp))
  rcases c with g | z
  · exact (mean_map _ _ _).trans_le (by simp)
  · have := ro_rare ν hB (call z) (Hop.calls_one z) u.2
    rw [lawWith_call] at this
    exact (mean_map _ _ _).trans_le this

namespace System
variable (Γ : System rel V P K)
/-- The simulated world for requests, as one host: the requests served, the simulator's state and the queries. -/
def simHost : (c : Ask G Z S W) → List (S × W) × Γ.σ × Log V → World RG V (c.Reply RG V P × List (S × W) × Γ.σ × Log V)
  | .other g, u => (·, u) <$> call (Sum.inl g)
  | .hash z, u => (fun v => (v, u.1, u.2.1, ⟨z, v⟩ :: u.2.2)) <$> own (Γ.patched u.2.1 z)
  | .prove s w, u => if Γ.Admits u.1 s w then (fun r => (r.1, (s, w) :: u.1, r.2, u.2.2)) <$> own (Γ.simulate s u.2.1)
      else pure (none, u)
/-- A guess has hit. -/
def Hit (u : List (S × W) × Γ.σ × Log V) : Prop := ∃ x ∈ u.1, ∃ z ∈ u.2.2, (x.1, Γ.secret x.2) ∈ Γ.guess u.2.1 z
theorem ideal_forget (B : Asker RG V S W P α) : (fun r => (r.1.1, r.1.2, r.2.sim, r.2.asked)) <$> Γ.ideal true (Γ.forget B) =
    B.serve Γ.simHost ([], Γ.start, []) := by
  rw [ideal_eq, forget, serve_serve_pair, Functor.map_map]
  refine serve_abs (fun u : List (S × W) × Γ.State => (u.1, u.2.sim, u.2.asked)) (fun c u => ?_) B _
  cases c with
  | other g => rfl
  | hash z =>
    simp only [forgetHost, simHost, serve_map, serve_call, idealHost, query, patched, Functor.map_map]
    cases Γ.set u.2.sim z <;> rfl
  | prove s w =>
    simp only [forgetHost, simHost]
    split
    · simp only [serve_map, serve_call, idealHost, Functor.map_map]
      conv_rhs => rw [← record_fst (Γ.simulate s u.2.sim) u.2.log, own_map, Functor.map_map]
    · rfl
theorem slack_eq (E : Env (G ⊕ Z) (Two RG V)) (B : Asker RG V S W P Prop) :
    Γ.slack E B = E.Pr (Γ.real B) - E.Pr ((fun r => r.1 ∨ Γ.Hit r.2) <$> B.serve Γ.simHost ([], Γ.start, [])) := by
  rw [slack, orGuessed_eq, ← ideal_forget, Functor.map_map]; rfl
theorem hit_eq' (E : Env (G ⊕ Z) (Two RG V)) (B : Asker RG V S W P α) :
    Γ.hit E B = E.Pr ((fun r => Γ.Hit r.2) <$> B.serve Γ.simHost ([], Γ.start, [])) := by
  rw [hit_eq, ← ideal_forget, Functor.map_map]; rfl
/-- `slack` from a coupling of single steps. The invariant relates the real table to the simulated world and its table, and
reads how many queries and requests are left. -/
theorem slack_le_of_steps {δ : ℝ} (h0 : 0 ≤ δ) {Inv : ℕ → Tab V → List (S × W) × Γ.σ × Log V → Tab V → Prop}
    (stay : ∀ (c : Ask G Z S W) u, Γ.Hit u → Leaves (fun r => Γ.Hit r.2) (Γ.simHost (RG := RG) c u))
    (less : ∀ k T u T', Inv (k + 1) T u T' → Inv k T u T')
    (hash : ∀ z k T u T', Inv (k + 1) T u T' → Coupled (fun r r' => let u' := (u.1, u.2.1, ⟨z, r'.1⟩ :: u.2.2)
      Γ.Hit u' ∨ r.1 = r'.1 ∧ Inv k r.2 u' r'.2) 1 0 (ro ν z T) (lawWith (ro ν) (Γ.patched u.2.1 z) T'))
    (prove : ∀ s w k T u T', Γ.Admits u.1 s w → Inv (k + 1) T u T' → Coupled (fun r r' => let u' := ((s, w) :: u.1, r'.1.2, u.2.2)
      Γ.Hit u' ∨ r.1 = r'.1.1 ∧ Inv k r.2 u' r'.2) 1 (.ofReal δ) (lawWith (ro ν) (Γ.prove s w) T)
      (lawWith (ro ν) (Γ.simulate s u.2.1) T'))
    {B : Asker RG V S W P Prop} (f : B.Fits q n) (first : Inv (q + n) (fun _ => none) ([], Γ.start, []) fun _ => none) :
    Γ.slack (rom E ν) B ≤ n * δ := by
  rw [slack_eq, sub_le_iff_le_add']
  refine ((rom E ν).pr_le_of_law (rom E ν) (k := 1) (e := n * δ) zero_le_one (by positivity) ?_).trans_eq (by rw [one_mul])
  rw [rom_law_true, rom_law_true, ENNReal.ofReal_one, one_mul, ← mean_add_const, ENNReal.ofReal_mul n.cast_nonneg,
    ENNReal.ofReal_natCast]
  refine mean_mono _ fun e _ => ?_
  rw [real, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  have := run_bad (h := under (romAns E ν) Γ.realHost) (h' := under (romAns E ν) Γ.simHost) (δ := .ofReal δ)
    (Bad := fun t => Γ.Hit t.1) (Inv := fun k s t => s.1 = t.1.1 ∧ s.2.1 = t.2.1 ∧ Inv k s.2.2 t.1 t.2.2) (fun c t b r hr => by
      obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact lawWith_leaves (stay c t.1 b) _ x hx) (fun c ⟨L, e, T⟩ ⟨u, e', T'⟩ k l ⟨a, b, i⟩ => ?_) (calls_or f.1 f.2) f.2
    (s := ([], e, fun _ => none)) (t := (([], Γ.start, []), e, fun _ => none)) ⟨rfl, rfl, first⟩ (fun r => ind r.1)
    (fun r => ind (r.1 ∨ Γ.Hit r.2.1)) (fun _ => ind_le_one _) fun r r' a => ind_mono fun x => a.symm.imp (fun e : r.1 = r'.1 => e ▸ x) id
  · rwa [one_mul] at this
  obtain rfl : L = u.1 := a
  obtain rfl : e = e' := b
  cases c with
  | other g =>
    simp only [under, realHost, simHost, lawWith_map, lawWith_call, romAns_inl, PMF.map_comp]
    refine Coupled.mono (coupled_maps _ fun _ _ => ?_) (fun _ _ r => r) le_rfl zero_le
    exact .inr ⟨rfl, rfl, rfl, i⟩
  | hash z =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' l
    simp only [under, realHost, simHost, lawWith_map, lawWith_call, lawWith_own, romAns_inr, PMF.map_comp]
    exact ((hash z k T u T' i).mono (fun _ _ r => r.imp id fun x => ⟨x.1, rfl, rfl, x.2⟩) le_rfl zero_le).map
  | prove s w =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' l
    simp only [under, realHost, simHost]
    split
    · rename_i a
      simp only [lawWith_map, lawWith_own, PMF.map_comp]
      exact ((prove s w k T u T' a i).mono (fun _ _ r => r.imp id fun x => ⟨x.1, rfl, rfl, x.2⟩) le_rfl (by simp)).map
    · simp only [lawWith_pure, PMF.pure_map]
      exact (Coupled.pure (.inr ⟨rfl, rfl, rfl, less _ _ _ _ i⟩)).mono (fun _ _ r => r) le_rfl zero_le
end System
end Vrf.Nizk
