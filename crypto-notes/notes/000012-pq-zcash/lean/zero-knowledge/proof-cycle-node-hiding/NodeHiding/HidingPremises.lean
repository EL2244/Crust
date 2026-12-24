import NodeHiding.ViewLaw
import NodeHiding.Causality
/-! The hiding premises of sampler_law (ViewAndSampler.lean): the stop of the trace, uniform m and (s, m), equal message laws for two satisfying witnesses, uniform columns. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F
attribute [local irreducible] tot dot hatK hatF ext oo ss ff W' GG sent runc
variable {P} {W W₂ : ℕ → ℕ → K} {x : Fin 8 → K}

theorem parts_congr {v v' : Vw K F} (n : ℕ) (h : ∀ i ≤ n, part i v = part i v') : parts v n = parts v' n := by
  induction n with
  | zero => rw [parts, parts, h 0 le_rfl]
  | succ n ih => rw [parts, parts, h _ le_rfl, ih fun i l => h i (by omega)]

theorem law_of {Ω B C : Type} [Finite Ω] [Nonempty Ω] {φ φ' : Ω → B} {L : Law B} (g : B → C)
    (a : (unif Ω).map φ = L) (b : (unif Ω).map φ' = L) :
    (unif Ω).map (fun μ => g (φ μ)) = (unif Ω).map fun μ => g (φ' μ) := by
  refine ext_E fun f => ?_
  simpa only [E_map] using congrArg (fun l => Law.E l fun v => f (g v)) (a.trans b.symm)

section stops
variable {Msg C : Type} (Ps : List C → Prop) (Pv : List C → Msg) (Γ : List Msg → C)
theorem run_len (n : ℕ) : (run Pv Γ n).2.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, List.length_cons, ih]
theorem run_app {i n : ℕ} (l : i ≤ n) : ∃ e, (run Pv Γ n).2 = e ++ (run Pv Γ i).2 := by
  induction l with
  | refl => exact ⟨[], rfl⟩
  | step _ ih => obtain ⟨e, h⟩ := ih; exact ⟨_ :: e, by simp only [run]; rw [List.cons_append, ← h]⟩
theorem trace_run (n : ℕ) : ∃ m ≤ n, trace Ps Pv Γ n = run Pv Γ m ∧ (∀ i < m, Ps (run Pv Γ i).2) ∧
    (m < n → ¬ Ps (run Pv Γ m).2) := by
  induction n with
  | zero => exact ⟨0, le_rfl, rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨m, l, e, a, b⟩ := ih
    by_cases g : Ps (run Pv Γ m).2
    · obtain rfl : m = n := by by_contra q; exact b (by omega) g
      refine ⟨m + 1, le_rfl, by simp only [trace, e, if_pos g, run], fun i hi => ?_, by simp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with q | rfl
      exacts [a i q, g]
    · exact ⟨m, by omega, by simp only [trace, e, if_neg g], a, fun _ => g⟩
end stops

theorem stops_fixed {Msg : Type} (Pv : List (Coin F) → Msg) (Γ : List Msg → Coin F) :
    let v := trace (InCut S) Pv Γ 43
    let w := trace (InLive S) Pv Γ 43
    w.2.length = stopAt S v.2 ∧ (w = v ∨ w.2.length ≤ 41) := by
  obtain ⟨m, l, e, a, b⟩ := trace_run (InCut S) Pv Γ 43
  obtain ⟨n, l', e', a', b'⟩ := trace_run (InLive S) Pv Γ 43
  have ag : ∀ i ≤ 43, Ag i (feed (run Pv Γ 43).2) (feed (run Pv Γ i).2) := fun i q => by
    obtain ⟨d, h⟩ := run_app Pv Γ q
    have := feed_app d (run Pv Γ i).2
    rwa [run_len, ← h] at this
  generalize feed (run Pv Γ 43).2 = c at ag
  have L : ∀ i ≤ 43, (InLive S (run Pv Γ i).2 ↔ Live S c i) := fun i q => by
    rw [InLive, run_len]; exact ⟨Ag.live S fun j r => (ag i q j r).symm, (ag i q).live S⟩
  have C : ∀ i ≤ 43, (InCut S (run Pv Γ i).2 ↔ Cut S c i) := fun i q => by
    rw [InCut, run_len]; exact ⟨Ag.cut S fun j r => (ag i q j r).symm, (ag i q).cut S⟩
  simp only [e, e', stopAt, run_len]
  rw [L m l]; rw [C m l] at b; rw [L n l'] at b'
  replace a : ∀ i < m, Cut S c i := fun i q => (C i (by omega)).mp (a i q)
  replace a' : ∀ i < n, Live S c i := fun i q => (L i (by omega)).mp (a' i q)
  have mn : m ≤ n := by by_contra q; exact b' (by omega) (a n (by omega)).1
  by_cases g : m < 43 ∧ Live S c m
  · rw [if_pos g]
    by_cases z : 23 ≤ m ∧ lam1 c = 0
    · obtain rfl : m = 23 := by by_contra q; exact (a 23 (by omega)).2.1 le_rfl z.2
      have u : n ≤ 33 := by by_contra q; exact ((a' 33 (by omega)).2.2.1 le_rfl).1 (by rw [z.2, zero_mul])
      have d : 33 ≤ n := by
        by_contra q
        exact b' (by omega) ⟨fun _ => g.2.1 (by omega), fun _ => g.2.2.1 (by omega), by omega, by omega, by omega⟩
      exact ⟨by rw [if_pos rfl]; omega, .inr (by omega)⟩
    · have bad : 40 ≤ m ∧ Bad K c := by
        by_contra q
        exact b g.1 ⟨g.2, fun r s => z ⟨r, s⟩, fun r s => q ⟨r, s⟩⟩
      have u : n ≤ 41 := by by_contra q; exact ((a' 41 (by omega)).2.2.2.1 le_rfl).2 bad.2
      have d : m ≠ n := fun q => b' (by omega) (q ▸ g.2)
      exact ⟨by rw [if_neg (by omega)]; omega, .inr u⟩
  · obtain rfl : m = n := by by_contra q; exact g ⟨by omega, a' m (by omega)⟩
    exact ⟨by rw [if_neg g], .inl rfl⟩

variable [Finite K] [Finite F]
theorem m_given (c : ℕ → Coin F) (l : lam1 c ≠ 0) :
    UnifGiven (unif (Mask K F)) (fun μ => μ.1) fun μ => (view S P W c μ).m := by
  refine given_of_law (unif _) (fun τ : Pad → F => ((0, fun p => atPos (fun k => τ k / scl c k) p) : Mask K F)) _ _
    (fun μ τ => add_zero _) fun μ => ?_
  simp only [view, Prod.fst_add, add_zero]
  refine unif_inj (pads_inj S P c l _ (nat μ.2) _ fun τ k => ?_)
  have := pos_rng k
  rw [Prod.snd_add, nat_add, nat_fun (atPos _), if_pos (by unfold k0; omega), atPos_pos]
theorem m_unif (c : ℕ → Coin F) (l : lam1 c ≠ 0) :
    (unif (Mask K F)).map (fun μ => (view S P W c μ).m) = unif _ :=
  ext_E fun f => by simpa only [E_map, E_const] using (m_given S c l).E fun _ b => f b

variable [CharP F 2]
theorem sm_unif (c : ℕ → Coin F) (h3 : SpanTest c) :
    (unif (Mask K F)).map (fun μ => ((view S P W c μ).s, (view S P W c μ).m)) = unif _ := by
  refine UnifGiven.unif ((m_given S c (left_ne_zero_of_mul h3.1)).comp fun ζ (i : Fin 64) => ss S (put ζ W) c i)
    (unif_of_shift _ fun τ => ?_)
  obtain ⟨σ, a⟩ := exists_s S c h3.2 fun i => τ i / lam2 c
  refine ⟨(σ, 0), fun μ => funext fun i => ?_⟩
  rw [add_s, a, mul_div_cancel₀ _ (right_ne_zero_of_mul h3.1), Pi.add_apply]

theorem pre_law (hZ : P.Z) (h : Sat S P x W) (h' : Sat S P x W₂) (cs : List (Coin F)) (g : InCut S cs) :
    (unif (Mask K F)).map (fun μ => msgs (prover S P W μ) cs)
      = (unif (Mask K F)).map fun μ => msgs (prover S P W₂ μ) cs := by
  obtain ⟨c, ag, nx⟩ : ∃ c, Ag cs.length (feed cs) c ∧ ∀ j, cs.length ≤ j → (c j).a = 1 ∧ (c j).t ≠ none :=
    ⟨fun j => if j < cs.length then feed cs j else ⟨1, 0, some (Fin.castLEEmb (by norm_num [n0]))⟩,
      fun j l => (if_pos l).symm, fun j l => by simp only [if_neg (not_lt.mpr l)]; simp⟩
  replace g := ag.cut S g
  simp only [msgs_eq S P _ _ cs ag]
  generalize cs.length = n at g nx
  by_cases a : n < 33
  · have l : lam1 c ≠ 0 := if q : 23 ≤ n then g.2.1 q else by rw [lam1, (nx 22 (by omega)).1]; exact one_ne_zero
    have e : ∀ v : Vw K F, parts v n = parts ⟨v.m, 0, 0, 0, 0, 0⟩ n := fun v => parts_congr n fun i q => by
      simp only [part, if_neg (show i ≠ 33 by omega), if_neg (show i ≠ 40 by omega), if_neg (show i ≠ 41 by omega),
        if_neg (show i ≠ 42 by omega)]
    have := law_of (fun m => parts (⟨m, 0, 0, 0, 0, 0⟩ : Vw K F) n) (m_unif S (P := P) (W := W) c l)
      (m_unif S (P := P) (W := W₂) c l)
    simpa only [← e] using this
  have h3 := g.1.2.2.1 (not_lt.mp a)
  by_cases b : n < 40
  · have e : ∀ v : Vw K F, parts v n = parts ⟨v.m, v.s, 0, 0, 0, 0⟩ n := fun v => parts_congr n fun i q => by
      simp only [part, if_neg (show i ≠ 40 by omega), if_neg (show i ≠ 41 by omega), if_neg (show i ≠ 42 by omega)]
    have := law_of (fun m => parts (⟨m.2, m.1, 0, 0, 0, 0⟩ : Vw K F) n) (sm_unif S (P := P) (W := W) c h3)
      (sm_unif S (P := P) (W := W₂) c h3)
    simpa only [← e] using this
  have h4 : FoldTest K c := ⟨if q : 41 ≤ n then (g.1.2.2.2.1 q).1 else by
    rw [lam3, (nx 40 (by omega)).1]; exact one_ne_zero, g.2.2 (not_lt.mp b)⟩
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp
    (if q : 42 ≤ n then g.1.2.2.2.2 q else (nx 41 (by omega)).2 : (c 41).t ≠ none)
  exact law_of (fun v => parts v n) (view_law S c hZ h h3 h4 ht) (view_law S c hZ h' h3 h4 ht)

theorem fed_cons {Msg C : Type} (Pv : List C → Msg) (a : C) (cs : List C) : fed Pv (a :: cs) = msgs Pv cs := rfl
omit [CharP F 2] in
theorem iop_msg (μ : Mask K F) (cs : List (Coin F)) :
    (iop S P).msg x W μ cs = if InCut S cs then some (prover S P W μ cs) else none := by simp only [iop]
omit [CharP F 2] in
theorem msgs_cut (μ : Mask K F) (cs : List (Coin F)) (g : InCut S cs) :
    msgs ((iop S P).msg x W μ) cs = (msgs (prover S P W μ) cs).map some := by
  induction cs with
  | nil => simp only [msgs, fed, iop, if_pos g, List.map]
  | cons a cs ih =>
    have := ih (g.tail S)
    simp only [msgs, fed, List.map] at this ⊢
    rw [this]; simp only [iop, if_pos g]

theorem fed_law (hZ : P.Z) (h : Sat S P x W) (h' : Sat S P x W₂) (cs : List (Coin F)) :
    (unif (Mask K F)).map (fun μ => fed ((iop S P).msg x W μ) cs)
      = (unif (Mask K F)).map fun μ => fed ((iop S P).msg x W₂ μ) cs := by
  induction cs with
  | nil => simp only [fed]
  | cons a cs ih =>
    by_cases g : InCut S cs
    · simp only [fed_cons, msgs_cut S _ cs g]
      exact law_of (List.map some) (pre_law S hZ h h' cs g) (Eq.refl _)
    · simp only [fed, iop_msg, if_neg g]
      exact law_of (List.cons none) ih (Eq.refl _)

omit [CharP F 2] in
theorem col_unif (t : ℕ) :
    (unif (Mask K F)).map (fun μ => S.col (colU S (put μ.1 W) (nat μ.2) t)) = unif _ := by
  refine unif_of_shift _ fun τ => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := S.col.surjective τ
  refine ⟨(zn fun ν p => if p = 0 then nat a ν else 0, fun p => if (p : ℕ) = 0 then b else 0), fun μ => ?_⟩
  have k : 0 ∈ range k0 := mem_range.mpr (by norm_num [k0])
  rw [← map_add]
  refine congrArg _ (Prod.ext (funext fun ν => ?_) ?_)
  · have : ∀ p, row (put (μ.1 + zn fun ν p => if p = 0 then nat a ν else 0) W) ν p
        = row (put μ.1 W) ν p + if p = 0 then a ν else 0 := fun p => by
      rw [put_add]
      refine congrArg (row (put μ.1 W) ν p + ·) ((row_put0 _ ν p).trans ?_)
      rw [nat_zn, nat_fin]
      by_cases q : p = 0 <;> simp [q]
    simp only [colU, Prod.fst_add, Pi.add_apply, hatK, this, add_mul, sum_add_distrib, ite_mul, zero_mul,
      sum_ite_eq', if_pos k, S.X0, eval_one, mul_one]
  · have : ∀ p, nat (fun p : Fin k0 => if (p : ℕ) = 0 then b else 0) p = if p = 0 then b else 0 := fun p => by
      rw [nat_fun fun p => if p = 0 then b else 0]
      by_cases q : p = 0 <;> simp [q]
    simp only [colU, Prod.snd_add, nat_add, hatF, this, add_mul, sum_add_distrib, ite_mul, zero_mul,
      sum_ite_eq', if_pos k, S.X0, eval_one, map_one, mul_one]
end NodeHiding
