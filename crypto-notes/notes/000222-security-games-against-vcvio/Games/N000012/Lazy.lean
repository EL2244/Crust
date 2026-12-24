import Ledger.Averages
import Ledger.PrfAndPreimageGames
import Ledger.ForgeryBound
import Games.Layer.Keyed
import Games.Layer.Once
import Games.Layer.Within
import Games.Layer.Rolls
import Games.N000012.Void
/-! Note 000012, the ledger with hash signatures: its programs and random function, plus games for a signature and a PRF, against the layer. -/
open Sylvanite ENNReal Hide Classical BigOperators
noncomputable section
namespace Games.N000012.Lazy
variable {N : ℕ} [NeZero N] {τ X : Type} [DecidableEq τ] [DecidableEq X]

theorem avg_eq {f : ℕ → ℚ} {p : Fin N → PMF Bool} {b} (h : ∀ v : Fin N, (f v : ℝ) = (p v b).toReal) :
    (avg N f : ℝ) = ((PMF.uniformOfFintype (Fin N)).bind p b).toReal := by
  rw [avg, PMF.bind_apply, tsum_fintype, toReal_sum fun _ _ => mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), Finset.sum_range]
  simp [h, div_eq_inv_mul, Finset.mul_sum]

theorem table_cons (L : Log X fun _ => Fin N) (x v) :
    (fun c => (Log.get (⟨x, v⟩ :: L : Log X fun _ => Fin N) c).map Fin.val) = Function.update (fun c => (L.get c).map Fin.val) x (some v.1) := by
  funext c; rw [get_cons]; by_cases e : c = x
  · subst e; simp
  · simp [e]

/-- A game of the note as a program. -/
def program : O τ → Comp (K τ ℕ) (fun _ => Fin N) Bool
  | .ret b => .pure b
  | .ask c k => .query c fun v => program (k v)
  | .coin k => .sample (PMF.uniformOfFintype (Fin N)) fun v => program (k v)
  | .note _ _ k | .flag _ _ k => program k

/-- `pr` is the chance under the random oracle. -/
theorem pr_eq (b) (p : O τ) : (pr N b p fun _ => none : ℝ) = (rom (unif _) (program (N := N) p) b).toReal := by
  suffices ∀ L : Log _ fun _ => Fin N, (pr N b p fun c => (L.get c).map Fin.val : ℝ) = (((program p).run (ro (unif _)) L).map Prod.fst b).toReal from this []
  induction p with
  | ret a => intro L; cases a <;> cases b <;> simp [pr, program, Comp.run, PMF.pure_map]
  | coin k ih => intro L; simp only [pr, program, Comp.run, PMF.map_bind]; exact avg_eq fun v => ih v L
  | note _ _ k ih | flag _ _ k ih => exact ih
  | ask c k ih =>
    intro L; simp only [pr, program, Comp.run, PMF.map_bind, ro]
    cases L.get c with
    | some v => simpa using ih v L
    | none => simp only [Option.map_none, PMF.bind_map]; exact avg_eq fun v => table_cons L c v ▸ ih v _

/-- A function that is uniform at the points of a list and 0 elsewhere. -/
def listed : List X → PMF (X → Fin N)
  | [] => PMF.pure 0
  | x :: l => (PMF.uniformOfFintype (Fin N)).bind fun v => (listed l).map (Function.update · x v)

theorem Ex_listed (l : List X) (f : (X → ℕ) → Bool) (b) :
    (Hide.Ex N l fun ω => if f ω = b then 1 else 0 : ℝ) = ((listed (N := N) l).bind (fun ω => PMF.pure (f fun x => ω x)) b).toReal := by
  induction l generalizing f with
  | nil => cases e : f (fun _ => 0) <;> cases b <;> simp [Hide.Ex, listed, e]
  | cons x l ih =>
    simp only [Hide.Ex, listed, PMF.bind_bind, PMF.bind_map]
    exact avg_eq fun v => (ih _).trans (by simp only [Function.comp_def, Function.apply_update (fun _ => Fin.val)])

theorem listed_update {α} {l : List X} {x} (h : x ∈ l) (ψ : (X → Fin N) → PMF α) :
    ((PMF.uniformOfFintype (Fin N)).bind fun u => (listed l).bind fun g => ψ (Function.update g x u)) = (listed l).bind ψ := by
  induction l generalizing ψ with
  | nil => cases h
  | cons y l ih =>
    simp only [listed, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    by_cases e : x = y
    · subst e; simp only [Function.update_idem, PMF.bind_const]
    · rw [PMF.bind_comm]; simp only [Function.update_comm (Ne.symm e)]
      exact congrArg _ (funext fun v => ih (by simpa [e] using h) fun g => ψ (Function.update g y v))

/-- For a program that asks only points of the list, this is the random oracle. -/
theorem rom_listed {α} {l : List X} {c : Comp X (fun _ => Fin N) α} (hc : Within l.toFinset c) : rom (unif _) c = (listed l).bind c.eval := by
  suffices ∀ L, (c.run (ro (unif _)) L).map Prod.fst = (listed l).bind fun g => c.eval (atop L g) from this []
  induction c with
  | pure a => simp [Comp.run, Comp.eval, PMF.pure_map]
  | sample p k ih => intro L; simp only [Comp.run, Comp.eval, PMF.map_bind, ih _ (hc _)]; exact PMF.bind_comm ..
  | query d k ih =>
    intro L
    simp only [Comp.run, Comp.eval, PMF.map_bind, ih _ (hc.2 _), ro]
    cases h : L.get d with
    | some r => simp [atop, h]
    | none =>
      rw [← listed_update (List.mem_toFinset.1 hc.1) fun g => (k (atop L g d)).eval (atop L g)]
      simp only [PMF.bind_map, Function.comp_def]
      congr; funext u; congr; funext g
      have : atop (⟨d, u⟩ :: L) g = atop L (Function.update g d u) := funext fun x => by
        rw [atop, atop, get_cons]
        by_cases e : x = d
        · subst e; simp [h]
        · simp [e]
      rw [this]; simp [atop, h]

/-- A program without coins other than dice asks finitely many points. -/
theorem exists_within {α} (d : Dice X (fun _ => Fin N) α) : ∃ l : List X, Within l.toFinset (dice d) := by
  suffices ∃ S : Finset X, Within S (dice d) from let ⟨S, h⟩ := this; ⟨S.toList, by simpa using h⟩
  induction d with
  | pure a => exact ⟨∅, trivial⟩
  | unif n k ih => choose S h using ih; exact ⟨Finset.univ.biUnion S, fun i => (h i).mono (Finset.subset_biUnion_of_mem S (Finset.mem_univ i))⟩
  | query x k ih =>
    choose S h using ih
    exact ⟨insert x (Finset.univ.biUnion S), Finset.mem_insert_self .., fun i =>
      (h i).mono ((Finset.subset_biUnion_of_mem S (Finset.mem_univ i)).trans (Finset.subset_insert ..))⟩

/-- A function of finitely many points is computed by a program. -/
theorem exists_program {α} (l : List X) (f : (X → Fin N) → α) (h : ∀ ω ω', (∀ x ∈ l, ω x = ω' x) → f ω = f ω') :
    ∃ d : Dice X (fun _ => Fin N) α, ∀ ω, (dice d).eval ω = PMF.pure (f ω) := by
  induction l generalizing f with
  | nil => exact ⟨.pure (f 0), fun ω => congrArg _ (h _ _ nofun)⟩
  | cons x l ih =>
    choose d hd using fun v => ih (fun ω => f (Function.update ω x v)) fun ω ω' e => h _ _ fun y hy => by
      by_cases c : y = x
      · subst c; simp
      · simpa [c] using e y (by simpa [c] using hy)
    exact ⟨.query x d, fun ω => (hd _ ω).trans (by simp)⟩

theorem Ex_add (l : List X) (f g : (X → ℕ) → ℚ) : (Hide.Ex N l fun ω => f ω + g ω) = Hide.Ex N l f + Hide.Ex N l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih => simp only [Hide.Ex, ih, Hide.avg, Finset.sum_add_distrib, add_div]

section
variable {f : Bool → (X → ℕ) → Bool} {d : Bool → Dice X (fun _ => Fin N) Bool} (h : ∀ b (ω : X → Fin N), (dice (d b)).eval ω = PMF.pure (f b fun x => ω x))
include h

/-- The form of the advantage in all models of privacy, for programs `d b` that compute the plays `f b`. -/
theorem guess_eq {l : List X} (hl : ∀ b, Within l.toFinset (dice (d b))) :
    ((|Hide.Ex N l (fun ω => (if f false ω = false then 1 else 0) + if f true ω = true then 1 else 0) - 1| : ℚ) : ℝ) =
      (adv (rom (unif _) (dice (d false))) (rom (unif _) (dice (d true)))).toReal := by
  have s (p : PMF Bool) : (p false).toReal = 1 - (p true).toReal := by
    have : p true + p false = 1 := by simpa using p.tsum_coe
    rw [← toReal_one, ← this, toReal_add (p.apply_ne_top _) (p.apply_ne_top _)]; ring
  rw [adv_toReal, rom_listed (hl _), rom_listed (hl _), funext (h false), funext (h true), Ex_add]
  push_cast
  rw [Ex_listed l (f false), Ex_listed l (f true), s, abs_sub_comm]
  congr 1; ring

/-- A bound that holds for all long lists holds under the random oracle. -/
theorem carry {ε : ℚ} (bound : ∃ l₀, ∀ l, l₀ ⊆ l → |Hide.Ex N l (fun ω => (if f false ω = false then 1 else 0) + if f true ω = true then 1 else 0) - 1| ≤ ε) :
    (adv (rom (unif _) (dice (d false))) (rom (unif _) (dice (d true)))).toReal ≤ ε := by
  obtain ⟨l₀, bound⟩ := bound
  choose l hl using fun b => exists_within (d b)
  rw [← guess_eq h (l := l₀ ++ (l false ++ l true)) fun b => (hl b).mono fun x => by cases b <;> simp +contextual]
  exact Rat.cast_le.2 (bound _ (List.subset_append_left ..))
end

/-- A distinguisher of the note as a program. -/
def tester : KeyedHops.Dist X → Comp X (fun _ => Fin N) Bool
  | .ret b => .pure b
  | .ask x k => .query x fun v => tester (k v)

/-- The advantage against a keyed function is that of the standard games for a PRF. -/
theorem adv_eq (F : ℕ → X → ℕ) (F' : Fin N → X → Fin N) (hF : ∀ (k : Fin N) x, F k x = F' k x) (D : KeyedHops.Dist X) : (KeyedHops.adv N F D : ℝ) =
    (prfReal (PMF.uniformOfFintype _) F' (tester D) true).toReal - (prfIdeal (tester (N := N) D) true).toReal := by
  rw [KeyedHops.adv, Rat.cast_sub]
  congr 1
  · refine avg_eq fun k => ?_
    induction D with
    | ret a => cases a <;> simp [KeyedHops.Dist.run, KeyedHops.ind, tester, Comp.eval]
    | ask x g ih => simpa only [KeyedHops.Dist.run, hF, tester, Comp.eval] using ih (F' k x)
  · suffices ∀ L : Log _ fun _ => Fin N, (D.lazy N fun c => (L.get c).map Fin.val : ℝ) = (((tester D).run (ro (unif _)) L).map Prod.fst true).toReal from this []
    induction D with
    | ret a => intro L; cases a <;> simp [KeyedHops.Dist.lazy, KeyedHops.ind, tester, Comp.run, PMF.pure_map]
    | ask c k ih =>
      intro L; simp only [KeyedHops.Dist.lazy, tester, Comp.run, PMF.map_bind, ro]
      cases L.get c with
      | some v => simpa using ih v L
      | none => simp only [Option.map_none, PMF.bind_map]; exact avg_eq fun v => table_cons L c v ▸ ih v _

section
open PrunedLedger PrunedLedger.Forge
variable (P : Params) (H : Hash ℕ) (S : PrunedLedger.Scheme ℕ) {U : ℕ} (A : (Fin U → ℕ × ℕ) → Adv U)

/-- The signature scheme under the ledger, with a uniform key below `N`. -/
def scheme (N : ℕ) [NeZero N] : Games.Scheme Empty Void ℕ ℕ (Fin N) ℕ where
  keygen := .sample (PMF.uniformOfFintype (Fin N)) fun r => .pure (S.pub r, r)
  sign _ r m := .pure (S.sign r m)
  verify pk m s := .pure (S.ver pk m s)

/-- A forger of the note as a program; one that stops outputs `(0, 0)`. -/
def tries : Euf → Comp (Empty ⊕ ℕ) (SumR Void fun _ => ℕ) (ℕ × ℕ)
  | .stop => .pure (0, 0)
  | .out m s => .pure (m, s)
  | .sign m k => .query (.inr m) fun s => tries (k s)

/-- The note's forger for account `i`, with its coins. -/
def reduction (N : ℕ) [NeZero N] (i : Fin U) : Forger Empty Void ℕ ℕ ℕ := fun pk =>
  .sample (PMF.uniformOfFintype ((Fin U → Fin N) × Fin N)) fun x => tries (forger P H S A i x.1 x.2 pk)

theorem forge_pr {α} [Fintype α] [Nonempty α] (e : α → Bool) : (Forge.pr e : ℝ) = ((PMF.uniformOfFintype α).bind (fun x => PMF.pure (e x)) true).toReal := by
  rw [Forge.pr, PMF.bind_apply, tsum_fintype, toReal_sum fun _ _ => mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum, Rat.cast_sum]
  exact Finset.sum_congr rfl fun x _ => by cases e x <;> simp

/-- `advEuf` is at most the chance of that forger in EUF-CMA. -/
theorem advEuf_le (i) : (advEuf P H S A N i : ℝ) ≤ (chance ((scheme S N).euf (reduction P H S A N i))).toReal := by
  have one (r : Fin N) (B : Euf) (l : List (ℕ × ℕ)) : ∃ o L, (tries B).sim ((scheme S N).signer (S.pub r) r) l = .pure (o, L) ∧
      (euf S r B (l.map Prod.fst) → o.1 ∉ L.map Prod.fst ∧ S.ver (S.pub r) o.1 o.2) := by
    induction B generalizing l with
    | stop => exact ⟨_, _, rfl, nofun⟩
    | out m s => exact ⟨_, _, rfl, by simp [euf]⟩
    | sign m k ih => exact ih _ ((m, _) :: l)
  rw [advEuf, forge_pr]
  refine toReal_mono (PMF.apply_ne_top _ _) ?_
  change _ ≤ PMF.map _ (PMF.bind _ fun r => PMF.bind _ _) _
  simp only [PMF.map_bind, unif_prod]
  rw [PMF.bind_comm]
  refine bind_le fun r => bind_le fun o => bind_le fun v => ?_
  obtain ⟨y, L, e, h⟩ := one r (forger P H S A i o v (S.pub r)) []
  rw [e]
  by_cases w : euf S r (forger P H S A i o v (S.pub r)) []
  · simp [w, scheme, Comp.bind, Comp.run, PMF.pure_map, h w]
  · simp [w]

/-- The note's distinguisher for account `i`, with its coins. -/
def asks (i : Fin U) : Comp ℕ (fun _ => Fin N) Bool := .sample (PMF.uniformOfFintype (Fin U → Fin N)) fun o =>
  .query 5 fun a => .query 4 fun b => .pure (dist P H S A i o fun j => if j = 5 then a else b)

/-- `advPrf` is its advantage in the standard games, if the keys that the hash derives lie below `N`. -/
theorem advPrf_eq (F : Fin N → ℕ → Fin N) (hF : ∀ (k : Fin N) j, H .key [k, j] = F k j) (i) : (advPrf P H S A N i : ℝ) =
    (prfReal (PMF.uniformOfFintype _) F (asks P H S A i) true).toReal - (prfIdeal (asks (N := N) P H S A i) true).toReal := by
  rw [advPrf, Rat.cast_sub, forge_pr, forge_pr]
  simp only [unif_prod, hF]
  congr 3
  · exact PMF.bind_comm ..
  · simp [prfIdeal, rom, asks, Comp.run, ro, Log.get, PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]

/-- The bound on forgery in the ledger, with the standard games as its hypotheses. -/
theorem forgery (F : Fin N → ℕ → Fin N) (hF : ∀ (k : Fin N) j, H .key [k, j] = F k j) {ε₁ ε₂ : ℚ}
    (h₁ : ∀ i, (chance ((scheme S N).euf (reduction P H S A N i))).toReal ≤ ε₁)
    (h₂ : ∀ i, (adv (prfReal (PMF.uniformOfFintype _) F (asks P H S A i)) (prfIdeal (asks (N := N) P H S A i))).toReal ≤ ε₂) :
    (Forge.pr fun sk : Fin U → Fin N => forges P H S sk (A fun a => hostKeys H S (sk a)) [] []) ≤ U * (ε₁ + ε₂) :=
  forgery_bound P H S A (fun i => Rat.cast_le.1 ((advEuf_le P H S A i).trans (h₁ i))) fun i =>
    Rat.cast_le.1 ((advPrf_eq P H S A F hF i).trans_le ((le_abs_self _).trans ((adv_toReal ..).ge.trans (h₂ i))))
end

end Games.N000012.Lazy
