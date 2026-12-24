import Vrf.Transparency.Quantum.Proof.Hidden.Quiet
/-! # The real end is the sealed game, and the ideal end does not depend on the bit -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post.Entries
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function Anchored
open scoped ENNReal
variable {X Key S F Sh C Sd Z P α β ρ ω : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] (c : Cipher Key F Sh)
  (T : Tester (Anchored.Says S F Sh) (Key × Key) P V) (keep : Bool) (hidden : X → Prop)
/-- What the steps need of the oracles. -/
structure Calm (g : Host (All.Ans X S F C P Sd V) ω) : Prop where
  again : ∀ z a w (ψ : (Fin 4 → F) → F ⊕ F → (Fin 4 → F) × ω → ℝ≥0∞), mean (g (.inl (.inl (.inr (.inl z)))) w) (fun r => mean (g (.inl (.inr a)) r.2) fun r' =>
      mean (g (.inl (.inl (.inr (.inl z)))) r'.2) (ψ r.1 r'.1)) =
    mean (g (.inl (.inl (.inr (.inl z)))) w) fun r => mean (g (.inl (.inr a)) r.2) fun r' => ψ r.1 r'.1 (r.1, r'.2)
  swap : ∀ a y w (ψ : All.Ans X S F C P Sd V y → ω → ℝ≥0∞), mean (g (.inl (.inr a)) w) (fun r => mean (g y r.2) fun r' => ψ r'.1 r'.2) =
    mean (g y w) fun r' => mean (g (.inl (.inr a)) r'.2) fun r => ψ r'.1 r.2
theorem calm_world (E₀ : Env Z V) : Calm (anchoredWorld (X := X) (S := S) (F := F) (C := C) (P := P) (Sd := Sd) E₀).answer where
  again z a w ψ := by
    simp only [anchoredWorld, Post.world, Core.beside, mean_map]
    refine mean_congr _ fun r hr => mean_congr _ fun r' _ => ?_
    refine (mean_map ..).trans ((mean_map ..).trans ((congrArg (mean · _)
      (ro_some _ ((congrFun (mem_ro _ hr).1 _).trans (Random.set_self ..)))).trans (mean_pure ..)))
  swap a y w ψ := by
    rcases y with ((y | y) | y) <;> simp only [anchoredWorld, Post.world, Core.beside, mean_map]
    · exact mean_comm ..
    · exact commutes_ro _ a y w.1.2 fun _ b t => ψ b ((w.1.1, t), w.2)
    · exact mean_comm ..
variable {g : Host (All.Ans X S F C P Sd V) ω} (hg : Calm g)
abbrev under' (g : Host (All.Ans X S F C P Sd V) ω) := loosen (N := N) hidden (flat c T keep g)
theorem mean_pass (x : Ora S F C P ⊕ Arg X S F Sd) (u) (ψ : _ → ℝ≥0∞) : mean (under' (N := N) c T keep hidden g (.pass (.inl x)) u) ψ =
    mean (g (.inl x) u.2) fun r => ψ (r.1, u.1, r.2) := by
  rw [under', loosen_other _ _ (by simp), flat, mean_under (t := u.1) (s := u.2), base, mean_lawWith_map, lawWith_call]
def keyedAt (z : Pk S F × F) : Below X Key S F Sh C P Sd V N (Fin 4 → F) := do
  let h ← points z.1 z.2; let k ← sample (unif Key); pure fun i => c.E k (h i)
include hg
theorem real_end (hc : (unif F).map c.cut = unif Key) (M : Server X Key S F Sh C P Sd V N α) (u φ) :
    out (under' c T keep hidden g) (sealed c (M.via (wipe c))) u φ =
    out (under' c T keep hidden g) (Prod.fst <$> M.serve (quiet c (keyedAt c)) []) u φ := by
  rw [sealed, via_via, out_via, out_serve]
  refine abs Prod.snd (fun _ => True) (by simp) (fun x ⟨s, u⟩ _ ψ => ?_) M φ ([], u) trivial
  rw [mean_under]
  rcases x with q | ⟨j, late, hid, p, y⟩
  · simp only [wipe, quiet, via_call, mean_lawWith_map]
  simp only [wipe, quiet, via_map, via_call]
  split_ifs with e
  · obtain ⟨rfl, rfl, -⟩ := e
    simp only [keyedAt, sealAt, points, firstPoint, mean_lawWith_map, mean_lawWith_seq, lawWith_call, mean_lawWith_sample,
      mean_lawWith_pure, ← hc, mean_map, loosen_once hidden _ j (a := .entry p y) trivial, Anchored.blind, and_self, if_true]
    have m := mean_pass (N := N) c T keep hidden (g := g)
    refine (m _ _ _).trans (Eq.trans ?_ (m _ _ _).symm)
    refine (mean_congr _ fun r _ => m _ _ _).trans (Eq.trans ?_ (mean_congr _ fun r _ =>
      (m _ _ _).trans (mean_congr _ fun r' _ => m _ _ _)).symm)
    exact (hg.again (p, y) (.entry p y) u.2 fun h a r => mean (unif F) fun z =>
      ψ (c.cut 0, Fin.cons (a.elim id id) h, fun i => c.E (c.cut z) (r.1 i)) (u.1, r.2)).symm
  · simp only [mean_lawWith_map]
omit hg

/-! ## The attacker's queries to points go by another name -/
abbrev Wide (V : Z → Type) (S F : Type) : Z ⊕ Pk S F × F → Type := Two V fun _ => Fin 4 → F
def wideHash {Q : Type} {A : Q → Type} (e : (x : All X S F C P Sd (Z ⊕ Pk S F × F)) → Prog Q A (All.Ans X S F C P Sd (Wide V S F) x)) :
    (x : All X S F C P Sd Z) → Prog Q A (All.Ans X S F C P Sd V x)
  | .inl (.inl (.inr (.inl z))) => e (.inr (.inr z))
  | .inl x => e (.inl x)
  | .inr z => e (.inr (.inl z))
def upM : (x : Mid X S F Sh C P Sd Z N) → Server X Key S F Sh C P Sd (Wide V S F) N (Mid.Ans X Key S F Sh C P Sd V N x)
  | .inl (.pass x) => wideHash (fun x => back' (.pass x)) x
  | .inl (.pub j l) => back' (.pub j l) | .inl (.label j l a) => back' (.label j l a) | .inl (.key j) => back' (.key j)
  | .inl (.prove s j j' l) => back' (.prove s j j' l)
  | .inr x => call (Sum.inr x)
def upA : (x : Anchored.Call (All X S F C P Sd Z) X F C N) → Prog (Anchored.Call (All X S F C P Sd (Z ⊕ Pk S F × F)) X F C N)
    (Anchored.Call.Reply (All.Ans X S F C P Sd (Wide V S F)) Key S F Sh C P) (x.Reply (All.Ans X S F C P Sd V) Key S F Sh C P)
  | .pass x => wideHash (fun x => call (Anchored.Call.pass x)) x
  | .put a b d e f => call (Anchored.Call.put a b d e f) | .audit l => call (Anchored.Call.audit l) | .lookup x => call (Anchored.Call.lookup x)
  | .rotate e => call (Anchored.Call.rotate e) | .steal j => call (Anchored.Call.steal j)
def narrow : (x : Mid X S F Sh C P Sd (Z ⊕ Pk S F × F) N) → List (Pk S F × F) →
    Below X Key S F Sh C P Sd V N (Mid.Ans X Key S F Sh C P Sd (Wide V S F) N x × List (Pk S F × F))
  | .inl (pt z), s => (·, z :: s) <$> points z.1 z.2
  | .inl (.pass (.inl x)), s => (·, s) <$> call (Transparency.Back.pass (Sum.inl x))
  | .inl (.pass (.inr (.inl z))), s => (·, s) <$> call (Transparency.Back.pass (Sum.inr z))
  | .inl (.pass (.inr (.inr z))), s => (·, s) <$> points z.1 z.2
  | .inl (.pub j l), s => (·, s) <$> call (Transparency.Back.pub j l)
  | .inl (.label j l a), s => (·, s) <$> call (Transparency.Back.label j l a)
  | .inl (.key j), s => (·, s) <$> call (Transparency.Back.key j)
  | .inl (.prove a j j' l), s => (·, s) <$> call (Transparency.Back.prove a j j' l)
  | .inr x, s => quiet c (fun _ => sample (unif _)) (.inr x) s
theorem up_narrow (x : Mid X S F Sh C P Sd Z N) (s) : (upM (V := V) x).serve (narrow c) s = quiet c (fun _ => sample (unif _)) x s := by
  rcases x with (((((_ | z | _) | _) | _) | _ | _ | _ | _) | x) <;> exact serve_call ..
variable (dig : Placed S F C → F) (le : F → F → Bool) (cutA : List (AnchorRow F) → List (List (AnchorRow F)))
  (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh))) (first : ℕ) [Inhabited C] [NeZero N]
theorem run_up (b) (A : Anchored.Attacker X Key S F Sh C P Sd V N) :
    (Anchored.run c dig le cutA cut first hidden b A).via upM = Anchored.run c dig le cutA cut first hidden b (A.via upA) := by
  have hb (q : BQ X S F Sh C P Sd Z N) : (back' q : Server X Key S F Sh C P Sd V N _).via upM = upM (.inl q) := via_call ..
  have hh (a) : (hashOf a : Server X Key S F Sh C P Sd V N _).via upM = hashOf a := by rw [hashOf, via_map, hb]; rfl
  have pl (j : Fin N) (p : Pub S F) (x : X) (y z kind com e) : (place dig first hidden j p x y z kind com e :
      Server X Key S F Sh C P Sd V N _).via upM = place dig first hidden j p x y z kind com e := by simp [place, upM]
  simp only [Anchored.run, via_bind, hb, via_map, via_serve, serve_via, upM]
  congr 1; funext p; congr 2; funext q t
  rcases q with (((_ | z | _) | _) | _) | ⟨new, x₀, x₁, com, e⟩ | _ | _ | e | _ <;> simp only [upA, wideHash, serve_call]
  iterate 5 (simp only [server, via_map, hb]; rfl)
  · simp only [server_put, via_ite, via_pure]; split; rfl
    cases t.slots.find? _ <;> simp only [Option.elim, join, renew, via_bind, via_ite, via_pure, via_map, hh, hb, pl, upM]
  · simp only [server, via_ite, via_pure, via_map, hb, upM]
  · simp only [server, via_ite, via_pure, via_bind, hb, hh, upM]
  · simp only [server_rotate]; split; swap; rfl
    simp only [turn, labels, anchors, carry, via_bind, via_ite, via_pure, via_map, via_mapM, via_each, hb, hh, pl, upM, wideHash]
    congr
  · simp only [server, via_ite, via_pure, via_map, hb, upM]
omit [Inhabited C] [NeZero N] in
include hg in
theorem nice_narrow : Nice (X := X) (C := C) (Sd := Sd) (N := N) hidden (c.cut 0) (under (under' c T keep hidden g) (narrow c)) Prod.fst where
  lab j x u o := ext_mean fun ψ => by
    simp only [mean_under (t := u.1) (s := u.2), narrow, mean_lawWith_map, lawWith_call, loosen_once _ _ _ o, mean_map]
  new j p y u n := ext_mean fun ψ => by
    simp only [narrow, quiet, show New true true (p, y) u.1 from ⟨rfl, rfl, n⟩, if_true, rnd, hashOf, back',
      firstPoint, mean_lawWith_map, mean_lawWith_seq, lawWith_call, mean_lawWith_sample, mean_lawWith_pure, under, mean_map]
  grow x u r hr := by
    replace hr := (PMF.mem_support_map_iff ..).1 hr; obtain ⟨r, hr, rfl⟩ := hr
    rcases x with (((((_ | z | _) | _) | _ | _) | _ | _ | _ | _) | ⟨j, late, hid, p, y⟩) <;>
      (replace hr := mem_lawWith_map.1 hr; obtain ⟨r, hr, rfl⟩ := hr; rfl)
  calm x y s ψ := by
    have := swap_one (h := under' (N := N) c T keep hidden g) (x := .pass (.inl (.inr (.name x)))) (fun y s ψ => by
      have nm u : under' (N := N) c T keep hidden g (.pass (.inl (.inr (.name x)))) u = flat c T keep g (.pass (.inl (.inr (.name x)))) u := rfl
      by_cases e : ∃ j a, y = .label j true a ∧ once hidden a
      · obtain ⟨j, a, rfl, e⟩ := e
        simp only [nm, loosen_once _ _ _ e, mean_map]; exact mean_comm ..
      · have : ∀ u, under' (N := N) c T keep hidden g y u = flat c T keep g y u := fun u => by
          rcases y with _ | _ | ⟨j, _ | _, a⟩ | _ | _ <;> first | rfl | exact if_neg fun o => e ⟨_, _, rfl, o⟩
        simp only [this, nm, flat, under, mean_map, base, mean_lawWith_map, lawWith_call]
        exact swap_one (hg.swap (.name x)) (base (Anchored.labelling c.E) T keep y s.1) s.2 fun a w => ψ a.1 (a.2, w))
      (narrow c y s.1) s.2 fun a w => ψ a.1 (a.2, w)
    simpa only [under, mean_map, narrow, mean_lawWith_map, lawWith_call] using this
include hg
theorem ideal_ends (set : Setting F Sh) {a} (A : Anchored.Attacker X Key S F Sh C P Sd V N) (hq : Law.Calls (· matches .put ..) A a) :
    ∃ S' : Below X Key S F Sh C P Sd V N Prop, ∀ b (φ : Prop → ℝ≥0∞), (∀ r, φ r ≤ 1) → ∀ u,
      out (under' c T keep hidden g) (Prod.fst <$> (Anchored.run c dig le cutA cut first hidden b A).serve
        (quiet c fun _ => sample (unif _)) []) u φ ≤ out (under' c T keep hidden g) S' u φ + (a * N : ℕ) * ((a * N : ℕ) / Fintype.card F) := by
  let S' : Server X Key S F Sh C P Sd (Wide V S F) N Prop := back' (.pub 0 (first ≤ 0)) >>= fun p : Pub S F =>
    Prod.fst <$> (A.via upA).serve (Anchored.sim c dig le cutA cut first hidden (c.cut 0)) ⟨0, p, [], [], fun _ => [], false⟩
  refine ⟨Prod.fst <$> S'.serve (narrow c) [], fun b φ h1 u => ?_⟩
  have N1 : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.pos_of_neZero N)
  have e : a + (N - 1) * a = a * N := by rw [← N1, Nat.add_sub_cancel]; ring
  have nice := nice_narrow (N := N) c T keep hidden hg
  rw [← funext₂ (up_narrow c), ← serve_via, run_up, out_serve, out_serve]
  simp only [Anchored.run, S', out_seq]; rw [← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  have s : r.2.1 = [] := nice.grow (.inl (.pub ..)) ([], u) r (by rwa [back', lawWith_call] at hr)
  have := last_run c dig le cutA cut (b := b) (first := first) nice set a (a * N) h1 (A.via upA) a 0 []
    (fun _ => ⟨0, r.1, [], [], fun _ => [], false⟩) ⟨0, r.1, [], [], fun _ => [], false⟩ r.2 (calls_via_one (fun x => ?_) hq)
    (calls_via_zero (fun x => ?_) _) (fun _ => ⟨by simp [Desk.blank], ⟨.nil, rfl, by simp⟩, by simp⟩) (by simp) (by simp [s, Desk.left, e])
  · simpa [Desk.left, e] using this
  all_goals rcases x with (((_ | z | _) | _) | _) | _ | _ | _ | _ | _ <;> exact Hop.calls_call _ le_rfl
end Vrf.Transparency.Post.Entries
