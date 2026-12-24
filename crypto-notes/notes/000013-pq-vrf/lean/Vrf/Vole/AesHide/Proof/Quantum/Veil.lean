import Vrf.Vole.AesHide.Proof.Quantum.View
import Vrf.Vole.AesHide.Proof.Quantum.Costs
import Vrf.Vole.AesHide.Proof.Tie
import Vrf.Vole.Proof.Quantum.Bridge
import Vrf.Math.Runs
/-! # The real prover under veiled salts is the first desk -/
noncomputable section
namespace Vrf.Vole.Moves
open Classical Common Nizk Qrom Function
open scoped ENNReal
variable {G Z St Pf A Ω D α : Type} {RG : G → Type} {V : Z → Type} {side : Table RG} {tab : Ω → Table V} {rep : A → Option Pf}

theorem stand_congr {K K' : St → Ω → PMF (A × Ω)} (p : Asker RG V St Unit Pf α) (t : List (St × A) × Ω)
    (h : ∀ s, (∀ y ∈ t.1, y.1 ≠ s) → K s = K' s) : lawWith (stand side tab rep K) p t = lawWith (stand side tab rep K') p t := by
  induction p generalizing t with
  | ret => rfl
  | draw ω k ih => exact congrArg _ (funext fun b => ih b t h)
  | ask x k ih =>
    cases x with
    | prove s _ =>
      simp only [lawWith, stand]
      rcases e : t.1.find? _ with _ | y
      · simp only [Option.elim_none, PMF.bind_map, comp_def]
        rw [h s fun y hy => by simpa using List.find?_eq_none.1 e y hy]
        exact congrArg _ (funext fun r => ih _ _ fun s' hs => h s' fun y hy => hs y (.tail _ hy))
      · simp only [Option.elim_some, PMF.pure_bind]; exact ih _ t h
    | _ => simp only [lawWith, stand, PMF.pure_bind]; exact ih _ t h
theorem fixed_served {Q Q' Q'' σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (g : Table R'')
    (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) (s : σ) :
    fixed g ((Prod.fst <$> p.serve k s).via f) = (lawWith (fun x s => fixed g ((k x s).via f)) p s).map Prod.fst := by
  have : fixed g ((p.serve k s).via f) = lawWith (fun x s => fixed g ((k x s).via f)) p s := by
    induction p generalizing s with
    | ret => rfl
    | draw ω k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih => erw [via_bind, fixed_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
  erw [via_bind, fixed_bind, this]; rfl
/-- A draw for each statement, made ahead or at its first request. -/
theorem stand_ahead [Fintype St] [Fintype D] [Nonempty D] (f : St → D → Ω → PMF (A × Ω)) (p : Asker RG V St Unit Pf α) (t φ) :
    mean (unif (St → D)) (fun c => mean (lawWith (stand side tab rep fun s => f s (c s)) p t) φ) =
      mean (lawWith (stand side tab rep fun s u => (unif D).bind (f s · u)) p t) φ := by
  induction p generalizing t with
  | ret => simp only [lawWith, mean_const]
  | draw ω k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b t
  | ask x k ih =>
    cases x with
    | prove s _ =>
      simp only [lawWith, stand]
      rcases e : t.1.find? _ with _ | y
      · simp only [Option.elim_none, mean_bind, mean_map, ← ih]
        rw [← Math.mean_unif_update s, mean_comm]
        refine mean_congr _ fun σ _ => ?_
        rw [mean_comm (f s σ t.2)]
        refine mean_congr _ fun c _ => ?_
        rw [update_self]
        refine mean_congr _ fun r _ => congrArg (mean · φ) (stand_congr _ _ fun s' hs => ?_)
        rw [update_of_ne (hs _ (.head _)).symm]
      · simp only [Option.elim_some, PMF.pure_bind]; exact ih _ t
    | _ => simp only [lawWith, stand, PMF.pure_bind]; exact ih _ t
end Vrf.Vole.Moves

namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Finset Function Moves
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {G α : Type} {RG : G → Type}

def isSalt : Z P → Bool | .inl (.salt _) => true | _ => false
/-- The prover hashes its statement into the salt, and hashes no other. -/
theorem prove_salt (s : P.St) (w) : ∃ f : Dg → Prog (Z P) (V P) _, (ops P).prove (say s) w = hash (.salt s) >>= f ∧
    ∀ σ, Law.Calls isSalt (f σ) 0 := by
  have ha : ∀ z : Z P, linkOf z = none → (isSalt z).toNat ≤ 0 := fun z h => by
    rcases z with z | z; cases z <;> first | rfl | cases h
    rfl
  have c (z : Pt P) (h : isSalt (.inl z) = false) : Cost isSalt (hash z) 0 := .call _ (by rw [h]; rfl)
  refine ⟨_, (Ops.prove_eq ..).trans (pure_bind ..), fun σ => (Cost.mono ?_ (le_refl 0)).2.law⟩
  refine .bind (a := 0) (b := 0) (.bind (a := 0) (b := 0) (c _ rfl) fun _ => Own.spent ha _) fun k =>
    .bind (a := 0) (b := 0) (.bind (a := 0) (b := 0) (Own.commit ha ..) fun a => .last ?_) fun _ => .map (Own.search ha ..)
  exact .bind (a := 0) (b := 0) (.bind (a := 0) (b := 0) (Own.lanes ha _) fun _ => c _ rfl) fun _ => .bind (a := 0) (b := 0) (Own.one ha _)
    fun _ => .bind (a := 0) (b := 0) (c _ rfl) fun _ => .bind (a := 0) (b := 0) (.pure _ _) fun _ => .bind (a := 0) (b := 0) (Own.chi ha _)
      fun _ => .last (c _ rfl)
/-- The table with the salts c at the statements in L. -/
def salts (L : P.St → Prop) (c : P.St → Dg) (u : Ω P) : Ω P :=
  (fun | .salt s => if L s then c s else u.1 (.salt s) | z => u.1 z, u.2)
def first (σ : Dg) : Fin 5 → Option Dg := fun i => if i.val < 1 then some σ else none
theorem runW_first (s : P.St) (w) (L c u) : runW (first (c s)) ((ops P).prove (say s) w) (salts L c u) =
    (val (tab (salts (fun _ => True) c u)) ((ops P).prove (say s) w), setSalt s (c s) (salts L c u)) := by
  obtain ⟨f, e, h⟩ := prove_salt s w
  set g := tab (cover (first (c s)) (salts L c u))
  have off := unmarked_trace g (h (c s))
  have tr : trace g (hash (.salt s) >>= f) = trace g (f (c s)) ++ [⟨.inl (.salt s), c s⟩] := trace_bind ..
  rw [e, runW, tr]
  refine Prod.ext ?_ (Prod.ext (funext fun z => ?_) rfl)
  · refine (val_bind ..).trans (.trans ((trace_congr g (g' := tab (salts (fun _ => True) c u)) (f (c s)) fun x hx => ?_).1).symm
      (by rw [val_bind]; simp [Cipher.hash, tab, salts, val, call]))
    have := off x hx
    obtain ⟨z | z | z, v⟩ := x
    · cases z <;> first | rfl | cases this
    all_goals rfl
  · by_cases a : z = .salt s
    · subst a; simp [stamp, setSalt, cover, first]
    · simp only [stamp, setSalt, update_of_ne a]
      split
      · next b =>
        obtain ⟨x, hx, b⟩ := b
        rcases List.mem_append.1 hx with hx | hx
        · have := off x hx; rw [b] at this
          cases z <;> first | rfl | cases this
        · rw [List.mem_singleton.1 hx] at b; exact (a (Sum.inl.inj b).symm).elim
      · rfl
theorem setSalt_salts (s : P.St) (L : List P.St) (c u) : setSalt s (c s) (salts (· ∈ L) c u) = salts (· ∈ s :: L) c u := by
  refine Prod.ext (funext fun z => ?_) rfl
  by_cases a : z = .salt s
  · subst a; simp [setSalt, salts]
  · simp only [setSalt, update_of_ne a]
    cases z <;> try rfl
    next s' => simp [salts, show s' ≠ s from fun e => a (congrArg _ e)]
variable [Fintype (Pt P)] [Fintype P.St] (side : Qrom.Table RG) {wit : Wits (S := P.S) P.R RG}
theorem veiled_eq (hw : ∀ s, NoDraw (wit s)) (p : Asker RG (V P) P.St Unit (Proof (ops P)) Prop) :
    (mean (μ P) fun ω => mean (fixed (Math.join side (tab ω)) ((veiled p).via (proving wit (ops P).prove))) ind).toReal =
      wins side tab (serving (witOf side wit) (dig 1 0)) p := by
  let f (s : P.St) (σ : Dg) (u : Ω P) : PMF (Option (Proof (ops P)) × Ω P) :=
    .pure ((witOf side wit s).elim (none, setSalt s σ u) fun w => runW (first σ) ((ops P).prove (say s) w) u)
  have K : serving (witOf side wit) (dig 1 0) = fun s u => (unif Dg).bind (f s · u) := funext₂ fun s u => by
    simp only [serving, f]
    cases witOf side wit s with
    | none => rfl
    | some w =>
      refine ext_mean fun φ => ?_
      simp only [Option.elim_some, dig, mean_bind, mean_map, mean_pure, Nat.not_lt_zero, false_and, exists_false]
      refine (Math.mean_unif_update (0 : Fin 5) _).symm.trans (.trans ?_ (mean_const (unif Five) _))
      refine mean_congr _ fun D _ => mean_congr _ fun σ _ => (mean_congr _ fun B _ => ?_).trans (mean_const ..)
      congr 2
      · funext i; by_cases h : i = 0; · subst h; simp [first]
        · have : ¬ i.val < 1 := fun x => h (Fin.ext (by omega)); simp [first, this]
      · simp [patch]
  rw [wins, K, played, mean_bind]
  have pre (ω : Ω P) : mean (fixed (Math.join side (tab ω)) ((veiled p).via (proving wit (ops P).prove))) ind =
      mean (unif (P.St → Dg)) fun T => mean (lawWith (fun c L => fixed (Math.join side (tab ω))
        ((veilHost T c L).via (proving wit (ops P).prove))) p []) fun r => ind r.1 := by
    erw [veiled, via_bind, via_sample, fixed_bind, Math.fixed_sample, mean_bind]
    exact mean_congr _ fun T _ => (congrArg (mean · ind) (fixed_served ..)).trans (mean_map ..)
  simp only [← stand_ahead, pre]
  refine congrArg _ ?_
  have inv : Involutive fun x : Ω P × (P.St → Dg) => (salts (fun _ => True) x.2 x.1, fun s => x.1.1 (.salt s)) := fun x =>
    Prod.ext (Prod.ext (funext fun z => by cases z <;> simp [salts]) rfl) (funext fun s => by simp [salts])
  refine .trans (mean_invol _ inv fun x => mean (lawWith (fun c L => fixed (Math.join side (tab x.1))
    ((veilHost x.2 c L).via (proving wit (ops P).prove))) p []) fun r => ind r.1).symm (mean_congr _ fun u _ => mean_congr _ fun c _ => ?_)
  set ω := salts (fun _ => True) c u
  let reply (s : P.St) := (witOf side wit s).bind fun w => val (tab ω) ((ops P).prove (say s) w)
  have real (s) : fixed (Math.join side (tab ω)) (proving wit (ops P).prove (.prove s ())) = .pure (reply s) := by
    simp only [proving, reply, witOf]
    rw [fixed_bind, fixed_wit side _ (hw s), PMF.pure_bind]
    cases val side (wit s) with
    | none => rfl
    | some x => exact (fixed_own ..).trans (fixed_eq_val _ (noDraw_prove (say s) x.1))
  refine mean_rel (fun L (t : List (P.St × Option (Proof (ops P))) × Ω P) => (∀ s, s ∈ L ↔ ∃ y ∈ t.1, y.1 = s) ∧
    t.2 = salts (· ∈ L) c u ∧ ∀ y ∈ t.1, y.2 = reply y.1) ?_ p ⟨by simp, ?_, by simp⟩ fun _ _ _ _ => rfl
  swap; · exact Prod.ext (funext fun z => by cases z <;> simp [salts]) rfl
  rintro x L ⟨l, _⟩ ⟨h1, rfl, h2⟩ φ φ' h
  cases x with
  | other x => exact (mean_pure ..).trans ((h _ _ _ ⟨h1, rfl, h2⟩).trans (mean_pure ..).symm)
  | hash z =>
    have : fixed (Math.join side (tab ω)) ((veil (fun s => u.1 (.salt s)) L z).via (proving wit (ops P).prove)) =
        .pure (tab (salts (· ∈ L) c u) z) := by
      rcases z with z | z | z
      · cases z <;> try rfl
        next s =>
          by_cases a : s ∈ L <;> simp only [veil, tab, salts, a, if_true, if_false]
          · exact (show _ = PMF.pure (ω.1 (.salt s)) from rfl).trans (congrArg PMF.pure (if_pos trivial))
          · rfl
      all_goals rfl
    simp only [veilHost, stand]
    erw [via_bind, fixed_bind, this, PMF.pure_bind]
    exact (mean_pure ..).trans ((h _ _ _ ⟨h1, rfl, h2⟩).trans (mean_pure ..).symm)
  | prove s _ =>
    simp only [veilHost, stand]
    erw [via_bind, via_call, fixed_bind, real, PMF.pure_bind]
    refine (mean_pure ..).trans ?_
    rcases e : l.find? _ with _ | y
    · have : f s (c s) (salts (· ∈ L) c u) = .pure (reply s, salts (· ∈ s :: L) c u) := by
        simp only [f, reply, ← setSalt_salts]
        cases witOf side wit s; exacts [rfl, congrArg _ (runW_first ..)]
      simp only [Option.elim_none, this, PMF.pure_map, mean_pure]
      exact h _ _ _ ⟨fun s' => by simp [h1, eq_comm], rfl, List.forall_mem_cons.2 ⟨rfl, h2⟩⟩
    · have m := List.mem_of_find?_eq_some e
      obtain rfl : y.1 = s := by simpa using List.find?_some e
      have a : y.1 ∈ L := (h1 _).2 ⟨y, m, rfl⟩
      simp only [Option.elim_some, mean_pure, id, h2 y m]
      exact h _ _ _ ⟨fun s' => by rw [← h1]; simp only [List.mem_cons]; exact or_iff_right_of_imp fun e => e ▸ a,
        congrArg (salts · c u) (funext fun s' => propext (by simp only [List.mem_cons]; exact (or_iff_right_of_imp fun e => e ▸ a).symm)), h2⟩
end Vrf.Vole.Cipher
