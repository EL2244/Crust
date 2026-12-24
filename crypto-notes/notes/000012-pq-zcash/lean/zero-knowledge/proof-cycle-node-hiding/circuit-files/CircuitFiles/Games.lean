import CircuitFiles.Fold
import NodeHiding.SeededDrawsSided
import NodeHiding.AllAttemptsSided
import NodeHiding.NodeProverStops
/-! Theorems 9, 11 and 12 and Corollary 10 for steps on inputs, with the circuits of a registry. -/
open Classical
noncomputable section
namespace StepInputs
open TowerField Reproofs Law MaskedHiding Adv NodeHiding NodeHiding.Files HidingResults RecursiveGate
open RecursiveVerifier.ProductDecider (kr Gm)
instance : Finite Leaf.Dg := .of_injective (fun d => (d.a, d.b, d.c, d.d)) fun _ _ e => by simp only [Prod.mk.injEq] at e; exact Leaf.D.ext e.1 e.2.1 e.2.2.1 e.2.2.2
instance : Nonempty Leaf.Dg := ⟨⟨0, 0, 0, 0⟩⟩
/-- A registry with plans, apps and advice for the ids in ids. -/
structure Family where
  g : Gt
  ids : List ℕ
  P : ℕ → Plan
  app : ℕ → App
  a : ℕ → Advice
/-- The checks pass. -/
def Family.ok (F : Family) : Bool := F.g.ok && F.ids.all fun i => ((F.P i).n ≤ 54 && okHeader F.g i (F.P i) && okApp F.g i (F.app i) (F.a i) && okFold F.g i (F.P i) (F.app i) (F.a i)) && okFile F.g.k (F.g.R.C i) (F.P i) && okInput F.g i (F.P i) (F.app i) (F.a i)
abbrev Hashes (Z : Type) := ℕ → Hsh (Fin 8 → KK) (Option (Vw KK FF)) (Coin FF) (Fin n0) KK Z 55 8
abbrev Masks := Dr (Mask KK FF) (Fin n0) KK 55 8
variable {Z Ob : Type} (S : Setup KK FF) (F : Family) (H : Hashes Z) (res : ℕ × Leaf.Dg → Record Z → Option Ob)
/-- An attempt at a step. The statement is an id and a root, and the prover runs its program on the table of the input. -/
def Family.steps : Two (ℕ × Leaf.Dg) Input (Pads KK FF 8) Masks (List FF) (Record Z) Ob :=
  let T := fun i => attempt (Ob := Ob) S F.g.k (F.g.R.C i) (F.P i) (registryTable F.g i) (H i) fun _ _ => none
  let w := fun i (x : Input) => x.table F.g i (F.app i) (F.a i)
  let cut := fun i (d : Pads KK FF 8) => ((fun e : Fin (F.P i).n => nat d.1 e, d.2) : (F.P i).Draws)
  ⟨fun s x => s.1 ∈ F.ids ∧ x.Valid F.g s.1 (F.app s.1) ∧ x.root = s.2, fun s x d => List.ofFn ((T s.1).pt [] (w s.1 x) (cut s.1 d)),
    fun s x d => (T s.1).att [] (w s.1 x) (cut s.1 d), res⟩
/-- Sim's input: the base with the root r, on the branch -/
def Input.sim (x : Input) (td r : Leaf.Dg) : Input := { x with root := r, br := true, td := td }
def Family.ideal (s : ℕ × Leaf.Dg) : Law (List FF) := (unif (Fin (F.P s.1).n → FF)).map List.ofFn

variable {F} (hx : S.x = AdjoinRoot.root fK) [Finite Z] (hZ : Nat.card Z = 2 ^ 256) (c : F.ok = true)
local notation "T" => Family.steps S F H res
omit [Finite Z] in
theorem sim_input {s x td} (v : (T).Valid s x) (e : trapdoor F.g.X.kt td = (F.g.X.t0, F.g.X.t1)) (r) : (T).Valid (s.1, r) (x.sim td r) :=
  ⟨v.1, ⟨v.2.1.kids, v.2.1.app, e⟩, rfl⟩
omit [Finite Z] in
theorem no_slots {s} (h : ¬ (F.P s.1).n ≠ 0) : F.ideal s = ret [] ∧ ∀ x d, (T).pt s x d = [] :=
  have z : ∀ f : Fin (F.P s.1).n → FF, List.ofFn f = [] := fun f => List.eq_nil_of_length_eq_zero (by simpa using h)
  ⟨(congrArg _ (funext z)).trans (bind_const _ _), fun _ _ => z _⟩
omit [Finite Z] in
include c in
/-- Theorem 11(c): the point is a function of the id, the children and the fold draws -/
theorem steps_point {s s' : ℕ × Leaf.Dg} {x x' : Input} (h : s.1 = s'.1 ∧ s.1 ∈ F.ids ∧ x.kids = x'.kids) : (T).pt s x = (T).pt s' x' := by
  simp only [Family.ok, Bool.and_eq_true, List.all_eq_true] at c
  obtain ⟨i, _⟩ := s; obtain ⟨_, _⟩ := s'; obtain ⟨rfl, m, k⟩ := h
  exact funext fun _ => congrArg List.ofFn (funext fun e : Fin (F.P i).n => input_point k S (c.2 _ m).1.2 (c.2 _ m).1.1.2 _ _ e.2)
omit [Finite Z] in
include hx c in
/-- Theorem 11(b): with the same children and fold draws, two steps share the accumulator -/
theorem steps_accumulator {s} {x x' : Input} (v : (T).Valid s x) (v' : (T).Valid s x') (k : x.kids = x'.kids) (d m m') : ((T).att s x d m).1 = ((T).att s x' d m').1 := by
  have p := congrFun (steps_point S H res c (s := s) ⟨rfl, v.1, k⟩) d
  simp only [Family.ok, Bool.and_eq_true, List.all_eq_true] at c
  have f := fun x (v : (T).Valid s x) => file_input S hx c.1 (c.2 _ v.1).1.2 (c.2 _ v.1).2 v.2.1
  exact Prod.ext p (Plan.prog_pub (okFile_ok (c.2 _ v.1).1.2) (f x v).1.one (f x' v').1.one (by rw [(f x v).2.1, (f x' v').2.1, v.2.2, v'.2.2])
    fun e l => congrFun (List.ofFn_injective p) ⟨e, l⟩).2
include hx hZ c
theorem steps_ok : ∃ L, (T).Ok F.ideal L δ (n0 * δ) := by
  simp only [Family.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at c
  choose L o using fun i (m : i ∈ F.ids) => file_ok S (registryTable F.g i) (H i) hx hZ (c.2 i m).1.2 (Ob := Ob) fun _ _ => none
  have v := fun s x (v : (T).Valid s x) => file_input S hx c.1 (c.2 _ v.1).1.2 (c.2 _ v.1).2 v.2.1
  refine ⟨fun s l => if m : s.1 ∈ F.ids then L _ m ((words F.g s.1 ++ s.2.l).map iK) fun e => l.getD e 0 else (unif Masks).map ((T).att s ⟨[], s.2, s.2, false, s.2, 0, 0⟩ 0), fun s x h => DV.kl ?_, fun s x d h => ?_⟩
  · have n := (c.2 _ h.1).1.1.1.1.1
    have := ((o _ h.1).point _ _ ⟨(v s x h).1, rfl⟩).dv.map List.ofFn
    refine Eq.mp (congrArg (DV · _ _) (ext_E fun f => ?_)) this
    simp only [E_map]
    rw [E_unif_prod, E_unif_prod (α := Fin 54 → FF), ← E_inj (ι := Fin.castLE n) (Fin.castLE_injective n)]
    refine E_congr _ fun π => E_congr _ fun d => ?_
    rw [show (fun e => π (Fin.castLE n e)) = fun e : Fin (F.P s.1).n => nat π e from funext fun e => by simp [nat, e.2.trans_le n, Fin.castLE]]
    rfl
  · have := (o _ h.1).proof _ _ ((fun e => nat d.1 e, d.2)) ⟨(v s x h).1, (v s x h).2.1.trans (by rw [h.2.2])⟩
    have e : ∀ f : Fin (F.P s.1).n → FF, (fun e : Fin (F.P s.1).n => (List.ofFn f).getD e 0) = f := fun f => funext fun e => by simp
    rw [dif_pos h.1]; erw [e]; exact this
theorem steps_law : ∃ D : ℕ × Leaf.Dg → Law (Record Z), ∀ s x, (T).Valid s x → DV ((T).one s x) (D s) ((n0 + 1) * δ) :=
  have ⟨L, o⟩ := steps_ok S H res hx hZ c; ⟨fun s => (F.ideal s).bind (L s), fun _ _ v => (o.one v).mono (le_of_eq (by ring))⟩
/-- Theorem 9 -/
theorem input_wi : (∃ D : ℕ × Leaf.Dg → Law _, ∀ s x, (T).Valid s x → KLle ((T).one s x) (D s) ((n0 + 1) * δ)) ∧
    ∀ (A : Adversary (Request (T).Valid) _) (n Q : ℕ), let g := fun b => stepG A (fun q => (T).one q.1.1 (q.1.2 b)) (fun q => res q.1.1) 8 n Q
      adv (g false) (g true) ≤ ε Q := by
  obtain ⟨D, o⟩ := steps_law S H res hx hZ c
  refine ⟨⟨D, fun s w v => (o s w v).kl⟩, fun A n Q => ?_⟩
  have := fun x => stepG_dv A (att' := fun q => D q.1.1) (by unfold δ; positivity) (fun q => o _ _ (q.2 x)) (fun q => res q.1.1) 8 n Q
  exact (adv_two (this false) (this true)).trans (le_of_eq (by unfold ε; ring_nf))
/-- Corollary 10 -/
theorem input_unlink {Req O Ans : Type} (A : Adversary Req Ans) (st : Req → ℕ × Leaf.Dg) (op : Bool → Req → NodeHiding.Op O Input)
    (ok : ∀ b q, (op b q).Ok ((T).Valid (st q))) (bad : Bool → Req → Law Ans) (rel) (n Q : ℕ) :
    let g := fun b => releases A (fun q => (op b q).run) (bad b) (fun q => (T).one (st q)) (fun q => res (st q)) rel 8 n Q
    let P := fun b => (g b).Pr fun o => o.2.2 = true
    adv ((g false).map Prod.fst) ((g true).map Prod.fst) ≤ ε Q + P false + P true := by
  intro g P
  obtain ⟨D, o⟩ := steps_law S H res hx hZ c
  have s := fun x => releases_side A (fun q => (op x q).run) (bad x) (fun q => (T).one (st q)) (fun q => res (st q)) rel
    (fun q => D (st q)) (by unfold δ; positivity) (fun q i e => o _ _ ((op x q).run_ok (ok x q) i e)) 8 n Q
  refine (adv_tri _ _ _).trans ((add_le_add (s false) (s true)).trans (le_of_eq ?_))
  rw [show ε Q = √(2 * (Q * ((n0 + 1) * δ))) by unfold ε; ring_nf, ← two_sqrt]
  ring
/-- Corollary 10, last part: x is all that is known of the input -/
theorem input_remask : ∃ D : ℕ × Leaf.Dg → Law _, ∀ {Y : Type} (ν : Law Y) (inp : Y → Input) s, (∀ x, (T).Valid s (inp x)) →
    KLle (ν.bind fun x => ((T).step 8 s (inp x)).map fun o => (x, o.2)) (ν.bind fun x => (D s).map fun o => (x, o)) (8 * (n0 + 1) * δ) := by
  obtain ⟨D, o⟩ := steps_law S H res hx hZ c
  refine ⟨fun s => (retry (D s) (res s) 8).map Prod.snd, fun ν inp s v => DV.kl ?_⟩
  simp only [Reproofs.map_map]
  refine (DV.bindR ν fun x _ => ((retry_dv (o s _ (v x)) (res s) 8).mono
    (mul_le_mul_of_nonneg_right (retry_len _ _ _) (o s _ (v x)).nonneg)).map _).mono (le_of_eq ?_)
  rw [E_const]; push_cast; ring
/-- Theorem 12(b): if base i is valid for some root, steps on sim inputs from base are within ε Q of the real steps -/
theorem input_sim {td} (e : trapdoor F.g.X.kt td = (F.g.X.t0, F.g.X.t1)) (ids : Set ℕ) (base : ℕ → Input) (v : ∀ i ∈ ids, ∃ r, (T).Valid (i, r) (base i)) (n Q : ℕ)
    (A : Adversary {q : (ℕ × Leaf.Dg) × Input // (T).Valid q.1 q.2 ∧ q.1.1 ∈ ids} _) :
    adv (stepG A (fun q => (T).one q.1.1 q.1.2) (fun q => res q.1.1) 8 n Q)
      (stepG A (fun q => (T).one q.1.1 ((base q.1.1.1).sim td q.1.1.2)) (fun q => res q.1.1) 8 n Q) ≤ ε Q := by
  obtain ⟨D, o⟩ := steps_law S H res hx hZ c
  have p : 0 ≤ (n0 + 1) * δ := by unfold δ; positivity
  exact (adv_two (stepG_dv A p (fun q => o _ _ q.2.1) _ 8 n Q) (stepG_dv A p (fun q => o _ _ (sim_input S H res (v _ q.2.2).choose_spec e _)) _ 8 n Q)).trans
    (le_of_eq (by unfold ε; ring_nf))

section seeded
variable {Ω P V Rq Rq' Nm X Y Str Wd Dg Seed Sd Os Tb Key I J : Type} (R : Rows X Str Wd Dg Seed Sd Os Tb Key (Pads KK FF 8) Masks 8) {pub : X → Y}
  (hs : R.Secret pub) [Finite Nm] [Finite X] [Finite Y] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg]
  [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key] [Finite I] [Finite J]
  (dec : X → (ℕ × Leaf.Dg) × Input)
include hs
/-- Theorem 11(b), the bounds -/
theorem input_share (g : Side Ω P V Rq _ Nm Str Os X 8) (q₁ q₂ : Rq) :
    let att := fun x => (T).att (dec x).1 (dec x).2
    let y := dec (g.inp q₂)
    (g.alike' R pub q₁ ≠ g.alike' R pub q₂ ∧ (T).Valid y.1 y.2 ∧ (F.P y.1.1).n ≠ 0 ∧
      ∀ ω, g.A ω = .req q₁ fun r₁ => .req q₂ fun r₂ => .done (decide (r₂.1 = r₁.1))) ∨
    (g.equal R q₁ ≠ g.equal R q₂ ∧ ∀ ω, g.A ω = .req q₁ fun r₁ => .req q₂ fun r₂ => .done (decide (r₂.2.1 = r₁.2.1))) →
    (g.real R att).w true ≤ 1 / 2 ^ 128 + g.prfs R att + g.col1 R pub att := by
  intro att y h
  have a := (le_abs_self _).trans (g.seed_hop1 R att hs)
  suffices (g.fresh' R pub att).w true ≤ 1 / 2 ^ 128 by linarith
  rcases h with ⟨n, s, p, hA⟩ | ⟨n, hA⟩ <;> simp only [Side.fresh', hA, eval, bind_const, w_map, decide_eq_true_eq]
  · rw [Pr_prod']
    refine E_le _ fun G => Pr_two (fun e => n (congrArg Prod.fst e))
      (fun d e => (att (g.inp q₂) d (G _)).1 = (att (g.inp q₁) e (G _)).1) fun e => ?_
    generalize (att (g.inp q₁) e _).1 = a
    obtain ⟨_, o⟩ := steps_ok S H res hx hZ c
    have := seeded_share_mass (((unif _).map ((T).pt y.1 y.2)).map fun l (e : Fin (F.P y.1.1).n) => l.getD e 0)
      (by have := ((o.point _ _ s).dv.map fun l (e : Fin (F.P y.1.1).n) => l.getD e 0).kl
          rw [Family.ideal, Reproofs.map_map (unif _) List.ofFn] at this
          simpa [δ, map_id'] using this)
      (by rw [Nat.card_fun, show Nat.card FF = _ from setup_binary.2.1, Nat.card_fin]; exact le_self_pow₀ (by norm_num) p) fun j => a.1.getD j 0
    refine le_trans ?_ this
    unfold Pr; rw [E_map, E_map]
    exact Pr_le _ fun d e => by rw [← e]; rfl
  · rw [Pr_prod]
    refine E_le _ fun G => Pr_two (fun e => n (congrArg Prod.fst e)) (fun d e : Masks => d.2.1 = e.2.1) fun e => ?_
    refine ((Pr_snd fun w : _ × (Fin n0 → Fin 8 → KK) => w.1 = e.2.1).trans
      ((Pr_fst fun w => w = e.2.1).trans (Pr_eq _))).trans_le ?_
    rw [Nat.card_fun, words_card S, Nat.card_fin, one_div, ← pow_mul]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by norm_num))
/-- Theorem 11(a) -/
theorem input_swap (hp : ∀ x x', pub x = pub x' → (dec x).1.1 = (dec x').1.1 ∧ (dec x).1.1 ∈ F.ids ∧ (dec x).2.kids = (dec x').2.kids)
    (a : Asker Ω P V Rq (List (Record Z) × Option Ob) Nm Str Os X) (raw : Bool → Rq → Str × Str) (st : Rq → ℕ × Leaf.Dg) (Q : ℕ) {prf col : ℝ} :
    let att := fun x => (T).att (dec x).1 (dec x).2
    let g := a.side' raw (fun q => res (st q)) 8
    (∀ b q, (dec (a.inp b q)).1 = st q ∧ (T).Valid (st q) (dec (a.inp b q)).2) →
    (∀ ω, (a.A ω).Always (fun q' q =>
      ((g false).equal R (q', 0) = (g false).equal R (q, 0) ↔ (g true).equal R (q', 0) = (g true).equal R (q, 0)) ∧
      ((F.P (st q).1).n ≠ 0 → ((g false).alike' R pub (q', 0) = (g false).alike' R pub (q, 0) ↔
        (g true).alike' R pub (q', 0) = (g true).alike' R pub (q, 0)))) []) →
    (∀ ω, ((g false).A ω).Reqs Q) → (∀ b, (g b).prfs R att ≤ prf ∧ (g b).col1 R pub att ≤ col) →
    adv ((g false).real R att) ((g true).real R att) ≤ ε Q + 2 * (prf + col) := by
  intro att g hv hA hQ ht
  obtain ⟨L₂, ok⟩ := steps_ok S H res hx hZ c
  have s := fun b ω => (g b).tabB R pub (T) ok (by unfold δ; positivity) (by unfold δ; positivity) (fun s => (F.P s.1).n ≠ 0)
    (fun s i d _ c => (no_slots S H res c).1.trans (congrArg _ ((no_slots S H res c).2 i d).symm)) dec (fun x x' e => steps_point S H res c (hp x x' e)) (fun q => st q.1)
    (fun q => ⟨(hv b q.1).1, by have := hv b q.1; rw [← this.1] at this; exact this.2⟩) _ Q (hQ ω)
  have c : adv ((g false).fresh' R pub att) ((g true).fresh' R pub att) ≤ √(2 * (Q * (δ + n0 * δ))) := by
    refine (adv_bind' _ _ _).trans (E_le _ fun ω => adv_two (s false ω) ?_)
    rw [lz2_pat _ _ _ _ (fun q => ((g true).alike' R pub q, q.2)) (fun q => ((g true).equal R q, q.2)) _ _
      ((g false).A ω) [] []
      (by simp) (always_mono (fun x y c => ?_) _ _ (steps_always _ _ _ (fun q => by simp) _ [] [] (by simp) (hA ω)))]
    · exact s true ω
    · simp only [Prod.mk.injEq]
      exact ⟨and_congr c.1 Iff.rfl, fun e => and_congr (c.2 e) Iff.rfl⟩
  have d := (g false).seed_hop1 R att hs
  have e := (g true).seed_hop1 R att hs
  have f := adv_three ((g false).real R att) ((g true).real R att) ((g false).fresh' R pub att) ((g true).fresh' R pub att)
  rw [show ε Q = √(2 * (Q * (δ + n0 * δ))) by unfold ε; ring_nf]
  linarith [(ht false).1, (ht false).2, (ht true).1, (ht true).2]
/-- Theorem 11(d) -/
theorem input_ops (hp : ∀ x x', pub x = pub x' → (dec x).1.1 = (dec x').1.1 ∧ (dec x).1.1 ∈ F.ids ∧ (dec x).2.kids = (dec x').2.kids)
    (G : OpGame Ω P V Rq Rq' _ _ Nm Str Os X I J) (σ : I → ℕ × Leaf.Dg) (k : Bool → Rq' → I × J) (Q : ℕ) {prf col : ℝ} :
    let att := fun x => (T).att (dec x).1 (dec x).2
    let out := fun q => res (dec (G.inp q)).1
    let g := G.side out 8
    (∀ q, σ (G.cls q).1 = (dec (G.inp q)).1 ∧ (T).Valid (dec (G.inp q)).1 (dec (G.inp q)).2) →
    (∀ b q', (G.op b q').Last fun q => G.cls q = k b q') → (∀ q, σ (k true q).1 = σ (k false q).1) →
    (∀ ω, (G.A ω).Always (fun q' q => (k false q' = k false q ↔ k true q' = k true q) ∧
      ((F.P (σ (k false q).1).1).n ≠ 0 → ((k false q').1 = (k false q).1 ↔ (k true q').1 = (k true q).1))) []) →
    (∀ b ω, ((g b).A ω).Reqs Q) → (∀ ω, ∃ n, (G.A ω).Reqs n) →
    (∀ b, (g b).prfs R att ≤ prf ∧ (g b).col1 R pub att + G.col' R pub att out b ≤ col) →
    adv ((g false).real R att) ((g true).real R att)
      ≤ ε Q + G.fail' R pub att out false + G.fail' R pub att out true + 2 * (prf + col) := by
  intro att out g hv hl hσ ha hQ hA ht
  obtain ⟨L₂, ok⟩ := steps_ok S H res hx hZ c
  let A := fun ω => NodeHiding.steps (fun q => res (σ (k false q).1)) (List.finRange 8) (seenA (G.A ω))
  have s := fun b => (g b).opsB R pub (T) ok (by unfold δ; positivity) (by unfold δ; positivity) (fun s => (F.P s.1).n ≠ 0)
    (fun s i d _ c => (no_slots S H res c).1.trans (congrArg _ ((no_slots S H res c).2 i d).symm)) dec (fun x x' e => steps_point S H res c (hp x x' e))
    (fun s c => ⟨_, (no_slots S H res c).1⟩) (fun i : I × Fin 8 => σ i.1) (fun q => (((G.cls q.1).1, q.2), (G.cls q.1).2))
    (fun q => ⟨(hv q.1).1.symm, (hv q.1).2⟩) A (fun q => (((k b q.1).1, q.2), (k b q.1).2)) _
    (fun ω => host_cut out _ (G.op b) (G.A ω))
    (fun ω => host_seen _ _ _ _ (fun q' => (hl b q').mono fun q e => ⟨by
      simp only [out, ← (hv q).1, e]; cases b <;> simp only [hσ], fun i => by simp only [e]⟩) _)
    (fun q' q => ¬ (((g b).equal R q' = (g b).equal R q ↔ G.cls q'.1 = G.cls q.1) ∧
      ((g b).alike' R pub q' = (g b).alike' R pub q ↔ (G.cls q'.1).1 = (G.cls q.1).1)))
    (fun q' q n => ⟨by rw [Prod.mk.injEq, (not_not.mp n).1]; simp only [Prod.ext_iff]; tauto,
      by rw [Prod.mk.injEq, (not_not.mp n).2]; simp only [Prod.ext_iff]; rfl⟩) (hQ b)
    fun ω => (hA ω).elim fun n a => ⟨_, steps_reqs _ _ _ n ((seenA_ok (fun _ _ => True) _).1 n a)⟩
  have a := s false
  have b := s true
  simp only [hσ] at b
  simp only [fun ω => lz2_pat (g false).h (fun q : Rq' × Fin 8 => (F.P (σ (k false q.1).1).1).n ≠ 0)
    (fun q => ((k false q.1).1, q.2)) (fun q => (((k false q.1).1, q.2), (k false q.1).2))
    (fun q => ((k true q.1).1, q.2)) (fun q => (((k true q.1).1, q.2), (k true q.1).2))
    (fun q => F.ideal (σ (k false q.1).1)) (fun q => L₂ (σ (k false q.1).1)) (A ω) [] [] (by simp)
    (always_mono (fun x y a => by
      have := a.1
      simp only [Prod.ext_iff] at this ⊢
      exact ⟨by tauto, fun s => by rw [a.2 s]⟩) _ _
      (steps_always _ _ _ (fun q => by simp) _ [] [] (by simp) ((seenA_ok _ _).2 _ (ha ω))))] at a
  have i : adv ((g false).fresh' R pub att) ((g true).fresh' R pub att) ≤ (_ + G.fail' R pub att out false
      + G.col' R pub att out false) + (_ + G.fail' R pub att out true + G.col' R pub att out true) :=
    (adv_tr _ _ _).trans (add_le_add a ((adv_comm _ _).trans_le b))
  have d := (g false).seed_hop1 R att hs
  have e := (g true).seed_hop1 R att hs
  have f := adv_three ((g false).real R att) ((g true).real R att) ((g false).fresh' R pub att) ((g true).fresh' R pub att)
  rw [show ε Q = √(2 * (Q * (δ + n0 * δ))) by unfold ε; ring_nf, ← two_sqrt]
  linarith [(ht false).1, (ht false).2, (ht true).1, (ht true).2]
omit hs c
/-- Theorem 12(c), seeded: C τ is the family with the constant τ; mk gives bases only where the checks pass -/
theorem input_zk (kt : Leaf.Dg) (C : Leaf.Dg × Leaf.Dg → Family) (hC : ∀ τ, (C τ).g.X.kt = kt ∧ ((C τ).g.X.t0, (C τ).g.X.t1) = τ)
    (H : _ → Hashes Z) (res : _ → ℕ × Leaf.Dg → Record Z → Option Ob) (R : _ → Rows X Str Wd Dg Seed Sd Os Tb Key _ _ 8) (g : _ → Side Ω P V Rq _ Nm Str Os X 8)
    (ids : Set ℕ) (Q : ℕ) (mk : Leaf.Dg → Law (Option (ℕ → Input))) (junk : Leaf.Dg → Law Bool) :
    let U := fun τ => Family.steps S (C τ) (H τ) (res τ)
    let att := fun τ x => (U τ).att (dec x).1 (dec x).2
    let B := fun τ => (g τ).real (R τ) (att τ)
    let Fn := trapdoor kt
    (∀ td base, (mk td).w (some base) ≠ 0 → (C (Fn td)).ok = true ∧ ∀ i ∈ ids, ∃ r, (U (Fn td)).Valid (i, r) (base i)) →
    (∀ td q, let y := dec ((g (Fn td)).inp q); (U (Fn td)).Valid y.1 y.2 ∧ y.1.1 ∈ ids) → (∀ τ ω, ((g τ).A ω).Reqs Q) →
    adv ((unif _).bind B) ((unif Leaf.Dg).bind fun td => (mk td).bind fun o => o.elim (junk td) fun base =>
        (g (Fn td)).fresh (R (Fn td)) fun x => (U (Fn td)).att (dec x).1 ((base (dec x).1.1).sim td (dec x).1.2))
      ≤ prg Fn B + ε Q + ((unif Leaf.Dg).bind mk).w none
        + (unif Leaf.Dg).E fun td => (g (Fn td)).prfs (R (Fn td)) (att (Fn td)) + (g (Fn td)).col (R (Fn td)) (att (Fn td)) := by
  intro U att B Fn hb hv hQ
  refine (adv_tr _ ((unif Leaf.Dg).bind fun td => B (Fn td)) _).trans ?_
  rw [add_assoc, add_assoc]
  refine add_le_add le_rfl ((adv_bind _ _ _).trans ?_)
  rw [w_bind, ← E_const (unif Leaf.Dg) (ε Q), ← E_add, ← E_add]
  refine E_mono _ fun td => ?_
  have p := (abs_nonneg _).trans (seeded_draws_side (R (Fn td)) (g (Fn td)) (att (Fn td)))
  generalize hp : (g (Fn td)).prfs (R (Fn td)) (att (Fn td)) + (g (Fn td)).col (R (Fn td)) (att (Fn td)) = y at p
  rw [← bind_const (mk td) (B _), w_eq, ← E_const (mk td) (ε Q), ← E_const (mk td) y, ← E_add, ← E_add]
  refine (adv_bind _ _ _).trans (E_mono' _ fun o ho => ?_)
  have e0 : 0 ≤ ε Q := Real.sqrt_nonneg _
  cases o with
  | none =>
    have l : ∀ p : Law Bool, p.w true ≤ 1 := fun p => by rw [w_eq]; exact E_le _ fun _ => by split_ifs <;> norm_num
    have := l (B (Fn td)); have := l (junk td); have := (B (Fn td)).nonneg true; have := (junk td).nonneg true
    simp only [Option.elim_none, if_true, adv, abs_le]
    constructor <;> linarith
  | some base =>
    obtain ⟨L, ok⟩ := steps_ok S (H _) (res _) hx hZ (hb td base ho).1
    have := seeded_draws_base (R (Fn td)) (g (Fn td)) _ ok (by unfold δ; positivity) (by unfold δ; positivity) (fun s => ((C (Fn td)).P s.1).n ≠ 0)
      (fun s i d _ c => have y := no_slots S (H (Fn td)) (res (Fn td)) c; y.1.trans (congrArg _ (y.2 i d).symm)) dec (fun s => (base s.1).sim td s.2) Q
      (fun q => ⟨(hv _ q).1, sim_input S _ _ ((hb td base ho).2 _ (hv _ q).2).choose_spec (by rw [(hC _).1, (hC _).2]) _⟩) (hQ _)
    rw [if_neg (Option.some_ne_none _), zero_add, ← hp, show ε Q = √(2 * (Q * (δ + n0 * δ))) by unfold ε; ring_nf]
    exact this
end seeded
end StepInputs
#print axioms StepInputs.steps_point
#print axioms StepInputs.steps_accumulator
#print axioms StepInputs.input_wi
#print axioms StepInputs.input_unlink
#print axioms StepInputs.input_remask
#print axioms StepInputs.input_sim
#print axioms StepInputs.input_share
#print axioms StepInputs.input_swap
#print axioms StepInputs.input_ops
#print axioms StepInputs.input_zk
