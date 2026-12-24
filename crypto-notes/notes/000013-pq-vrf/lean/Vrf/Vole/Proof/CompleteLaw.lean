import Vrf.Vole.Proof.CompleteRun
import Vrf.Vole.Proof.Stall
/-! # An honest proof fails only if no counter is valid -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z α : Type} {V : Z → Type}

/-- An environment whose answers are those of fixed tables. `Ext g s`: the tables g agree with all answers up to the state s. -/
structure Tabled (F : Env Z V) where
  Ext : ((z : Z) → V z) → F.σ → Prop
  step : ∀ z s g, ∀ r ∈ (F.answer z s).support, Ext g r.2 → Ext g s ∧ g z = r.1
  some : ∀ s, ∃ g, Ext g s
theorem Tabled.mem_fixed {F : Env Z V} (A : Tabled F) {g} {p : Prog Z V α} {s r} (hr : r ∈ (lawWith F.answer p s).support)
    (e : A.Ext g r.2) : A.Ext g s ∧ r.1 ∈ (fixed g p).support := by
  induction p generalizing s with
  | ret a => obtain rfl : r = (a, s) := by simpa [lawWith] using hr
             exact ⟨e, by simp [fixed]⟩
  | draw p k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ⟨(ih b h).1, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, (ih b h).2⟩⟩
  | ask z k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨e', h'⟩ := ih _ h
    obtain ⟨e'', hz⟩ := A.step _ _ _ _ hb e'
    exact ⟨e'', by rw [fixed, hz]; exact h'⟩
def Tabled.random (ν : (z : Z) → PMF (V z)) : Tabled (.random ν) := ⟨Extends, fun _ _ _ _ hr e => ro_keeps ν hr e, exists_extends ν⟩

namespace Ops
variable (O : Ops R Z V) {St W K : Type} (U : Outer R St W K)
/-- No counter is valid at the digest h. -/
def Stuck (short : S.Chal → Prop) (g : (z : Z) → V z) (h : O.C.D) : Prop := ∀ i, ∀ c ∈ val g (O.C.last h i), c = 0 ∨ ¬ short c
/-- The prover up to its search. -/
def before (s : St) (w : W) :
    Prog Z V ((O.Salt × O.T.Tops × Bits S.Head) × O.C.D × (Fin O.C.counters × S.Chal × O.T.Open → Proof O)) := do
  let y ← sample (U.wit s w)
  let sent ← O.nonce
  let σ ← O.salt (U.st s) sent
  let k ← O.coins (U.st s) σ y.1
  let d ← O.draft (U.st s, y.2) y.1 sent σ k
  pure ((σ, k.1, y.1 ∘ .inl), d)
theorem system_prove (F once t s w) : (O.system F U once t).prove s w = O.before U s w >>= fun y =>
    Option.map y.2.2 <$> O.search y.2.1 (O.T.reveal y.1.1 y.1.2.1 y.1.2.2) (List.finRange _) := by
  simp only [system, before, prove_eq, bind_assoc, pure_bind]
variable {O U} {short : S.Chal → Prop} (hT : O.T.Correct short)
include hT
theorem stuck_of_none {g h σ a δ} {l : List (Fin O.C.counters)} (e : val g (O.search h (O.T.reveal σ a δ) l) = none) :
    ∀ i ∈ l, ∀ c ∈ val g (O.C.last h i), c = 0 ∨ ¬ short c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [search, val_bind] at e
    rw [List.forall_mem_cons]
    split at e
    · next c hc =>
      split at e
      · next h0 => exact ⟨by simp [hc, h0], ih e⟩
      · rw [val_bind] at e
        split at e
        · cases e
        · next ho =>
          refine ⟨fun c' hc' => .inr fun s => ?_, ih e⟩
          obtain rfl : c = c' := by simpa [hc] using hc'
          obtain ⟨o, h⟩ := Option.isSome_iff_exists.1 ((hT.some g σ a δ c).2 s)
          exact ho o h
    · next hc => exact ⟨fun c h => (hc c h).elim, ih e⟩
omit hT
variable (O U) in
/-- A system whose prover searches for a counter, whose proofs are accepted, and whose search fails only where `stuck` holds. -/
structure Searches (N : Nizk.System U.rel V (Proof O) K) (stuck : ((z : Z) → V z) → O.C.D → Prop) : Prop where
  accepts : ∀ g s w π, U.rel s w → some π ∈ (fixed g (N.prove s w)).support → fixed g (N.verify s π) = .pure true
  split : ∃ f : O.Salt × O.T.Tops × Bits S.Head → (h : O.C.D) → Prog Z V (Option (Fin O.C.counters × S.Chal × O.T.Open)),
    (∀ s w, N.prove s w = O.before U s w >>= fun y => Option.map y.2.2 <$> f y.1 y.2.1) ∧
    ∀ y h, NoDraw (f y h) ∧ ∀ g, val g (f y h) = none → stuck g h
section Searches
variable {N : Nizk.System U.rel V (Proof O) K} {stuck} (hN : O.Searches U N stuck) {E : Env Z V} (A : Tabled E) {Φ : O.C.D → E.σ → ℝ≥0∞}
  (step : ∀ h z s, mean (E.answer z s) (fun r => Φ h r.2) ≤ Φ h s) (one : ∀ h s, (∀ g, A.Ext g s → stuck g h) → 1 ≤ Φ h s)
include hN A step one
/-- The chance that an honest proof is missing or refused, by a potential that is 1 where no counter is valid. -/
theorem Searches.fail_le {s w} (hw : U.rel s w) (u : E.σ) :
    mean (lawWith E.answer (N.prove s w >>= fun π => π.elim (pure false) (N.verify s)) u)
      (fun r => ind (r.1 = false)) ≤ mean (lawWith E.answer (O.before U s w) u) fun r => Φ r.1.2.1 r.2 := by
  calc _ ≤ mean (lawWith E.answer (N.prove s w) u) fun r => ind (r.1 = none) := by
        rw [mean_lawWith_seq]
        refine mean_mono _ fun ⟨π, u'⟩ hr => ?_
        cases π with
        | none => simp [lawWith]
        | some π =>
          refine mean_le _ fun r' hr' => (ind_neg ?_).le.trans zero_le
          obtain ⟨g, e⟩ := A.some r'.2
          obtain ⟨e', h'⟩ := A.mem_fixed hr' e
          rw [Option.elim_some, hN.accepts g s w π hw (A.mem_fixed hr e').2] at h'
          simpa using h'
    _ ≤ _ := by
        obtain ⟨f, hp, hf⟩ := hN.split
        rw [hp, mean_lawWith_seq]
        refine mean_mono _ fun r _ => ?_
        rw [mean_lawWith_map]
        refine (mean_mono _ fun r' hr' => ?_).trans (mean_lawWith_le_potential (step r.1.2.1) _ r.2)
        by_cases c : r'.1 = none
        · refine (ind_le_one _).trans (one _ _ fun g e => (hf r.1.1 _).2 g ?_)
          rw [← (mem_fixed_val g (hf ..).1).1 (A.mem_fixed hr' e).2, c]
        · rw [ind_neg (by simpa using c)]; exact zero_le
theorem Searches.incomplete_le {G : Type} {RG : G → Type} (E' : Env G RG) (B : Nizk.World RG V (St × W)) (u : E'.σ × E.σ) :
    mean (lawWith (Core.beside E' E).answer (B >>= fun x => Nizk.own (N.prove x.1 x.2 >>= fun π =>
        π.elim (pure false) (N.verify x.1)) >>= fun ok => pure (U.rel x.1 x.2 ∧ ok = false)) u) (fun r => ind r.1) ≤
      mean (lawWith (Core.beside E' E).answer B u) fun x =>
        mean (lawWith E.answer (O.before U x.1.1 x.1.2) x.2.2) fun r => Φ r.1.2.1 r.2 := by
  refine (mean_lawWith_seq ..).le.trans (mean_mono _ fun x _ => (mean_lawWith_seq ..).le.trans ?_)
  simp only [mean_lawWith_pure]
  by_cases hw : U.rel x.1.1 x.1.2
  · simp only [hw, true_and]
    exact (lawWith_beside_own E' E _ x.2 fun r => ind (r.1 = false)).le.trans (hN.fail_le A step one hw _)
  · simp [hw]
omit A step one in
/-- On random oracles, where `bad` tests the counters of a digest on points of its own. -/
theorem Searches.complete_rom (ν : (z : Z) → PMF (V z)) {H : Type} [Fintype H] {own : Z → Option H} {bad : H → Prog Z V Prop} {ε : ℝ≥0∞}
    (loc : ∀ h, (bad h).Calls (fun z => own z ≠ some h) 0) (rare : ∀ h, odds ν (bad h) (fun _ => none) ≤ ε)
    (plain : ∀ h, NoDraw (bad h)) (d : O.C.D → H) (tests : ∀ g h, stuck g h → val g (bad (d h)))
    (quiet : ∀ s w, Law.Calls (fun z => (own z).isSome) (O.before U s w) 0) {G : Type} {RG : G → Type} (E' : Env G RG)
    {B : Nizk.World RG V (St × W)} {q : ℕ} (hB : Law.Calls Sum.isRight B q) :
    (Nizk.rom E' ν).law (B >>= fun x => Nizk.own (N.prove x.1 x.2 >>= fun π =>
        π.elim (pure false) (N.verify x.1)) >>= fun ok => pure (U.rel x.1 x.2 ∧ ok = false)) True ≤
      (min (q + 1) (Fintype.card H) : ℕ) * ε := by
  rw [Env.law_true]
  refine (mean_map _ _ _).le.trans (mean_le _ fun s _ => ?_)
  have h1 := rare_key ν loc rare E' hB (fun x u => mean (lawWith (ro ν) (O.before U x.1 x.2) u)
    fun r => odds ν (bad (d r.1.2.1)) r.2) (fun x u => odds_after _ loc rare (quiet x.1 x.2) (fun y => d y.2.1) u)
    (fun x u => odds_after_all ν (O.before U x.1 x.2) (fun y => d y.2.1) u) s
  have h2 := hN.incomplete_le (.random ν) (Φ := fun h => odds ν (bad (d h))) (fun h z u => (odds_step ..).le)
    (fun h u st => odds_one _ (plain _) fun g e => tests g h (st g e)) E' B (s, fun _ => none)
  rw [← rom_answer] at h2
  exact h2.trans h1
end Searches
variable (hO : O.Plain) (hA : O.Accepts) (hU : U.Honest) (hC : U.Carries)
include hT hO hA hU hC
theorem searches (F once t) : O.Searches U (O.system F U once t) (O.Stuck short) where
  accepts g s w π hw h := by
    obtain ⟨y, hy, h⟩ := (mem_fixed_bind g).1 h
    have hy' : y ∈ (U.wit s w).support := by simpa [sample, fixed] using hy
    obtain ⟨a, c, hm⟩ := first_answer g hT hO h
    show fixed g (if U.fits s π.later.m1 then O.verify (U.st s) π else pure false) = _
    rw [if_pos (hm ▸ hC.1 s w y hy' a c), hA g _ _ (hU s w hw y hy') π h]
  split := ⟨fun y h => O.search h (O.T.reveal y.1 y.2.1 y.2.2) (List.finRange _), O.system_prove U F once t, fun _ _ =>
    ⟨noDraw_search hO (hT.reveal _ _ _) _, fun _ e i => stuck_of_none hT e i (List.mem_finRange i)⟩⟩
variable {E : Env Z V} (A : Tabled E) {Φ : O.C.D → E.σ → ℝ≥0∞}
  (step : ∀ h z s, mean (E.answer z s) (fun r => Φ h r.2) ≤ Φ h s) (one : ∀ h s, (∀ g, A.Ext g s → O.Stuck short g h) → 1 ≤ Φ h s)
include A step one
theorem fail_le (F once t) {s w} (hw : U.rel s w) (u : E.σ) :
    mean (lawWith E.answer ((O.system F U once t).prove s w >>= fun π => π.elim (pure false) ((O.system F U once t).verify s)) u)
      (fun r => ind (r.1 = false)) ≤ mean (lawWith E.answer (O.before U s w) u) fun r => Φ r.1.2.1 r.2 :=
  (searches hT hO hA hU hC F once t).fail_le A step one hw u
theorem incomplete_le (F once t) {G : Type} {RG : G → Type} (E' : Env G RG) (B : Nizk.World RG V (St × W)) (u : E'.σ × E.σ) :
    mean (lawWith (Core.beside E' E).answer (B >>= fun x => Nizk.own ((O.system F U once t).prove x.1 x.2 >>= fun π =>
        π.elim (pure false) ((O.system F U once t).verify x.1)) >>= fun ok => pure (U.rel x.1 x.2 ∧ ok = false)) u) (fun r => ind r.1) ≤
      mean (lawWith (Core.beside E' E).answer B u) fun x =>
        mean (lawWith E.answer (O.before U x.1.1 x.1.2) x.2.2) fun r => Φ r.1.2.1 r.2 :=
  (searches hT hO hA hU hC F once t).incomplete_le A step one E' B u
omit A step one in
theorem complete_rom (ν : (z : Z) → PMF (V z)) {H : Type} [Fintype H] {own : Z → Option H} {bad : H → Prog Z V Prop} {ε : ℝ≥0∞}
    (loc : ∀ h, (bad h).Calls (fun z => own z ≠ some h) 0) (rare : ∀ h, odds ν (bad h) (fun _ => none) ≤ ε)
    (plain : ∀ h, NoDraw (bad h)) (d : O.C.D → H) (tests : ∀ g h, O.Stuck short g h → val g (bad (d h)))
    (quiet : ∀ s w, Law.Calls (fun z => (own z).isSome) (O.before U s w) 0) (F once t) {G : Type} {RG : G → Type} (E' : Env G RG)
    {B : Nizk.World RG V (St × W)} {q : ℕ} (hB : Law.Calls Sum.isRight B q) :
    (Nizk.rom E' ν).law (B >>= fun x => Nizk.own ((O.system F U once t).prove x.1 x.2 >>= fun π =>
        π.elim (pure false) ((O.system F U once t).verify x.1)) >>= fun ok => pure (U.rel x.1 x.2 ∧ ok = false)) True ≤
      (min (q + 1) (Fintype.card H) : ℕ) * ε :=
  (searches hT hO hA hU hC F once t).complete_rom ν loc rare plain d tests quiet E' hB
end Ops
end Vrf.Vole
