import NodeHiding.ToyCircuits
import NodeHiding.SendingOrderSampler
/-! The sampler against any strategy; the span tests. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F
attribute [local irreducible] tot dot hatK hatF ext oo ss ff W' GG sent runc
variable {P} {W : ℕ → ℕ → K} {x : Fin 8 → K} {c c' : ℕ → Coin F} {n : ℕ}

theorem sumRun_congr {y y' : ℕ → F} (m m' : ℕ → F) (a : F) (n : ℕ) (h : ∀ i < n, y i = y' i) :
    sumRun y m m' a n = sumRun y' m m' a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRun, sumRun, h n (by omega), ih fun i l => h i (by omega)]

theorem Ag.runc (h : Ag n c c') (l : 40 ≤ n) (m s) : runc S P x c m s = runc S P x c' m s := by
  have a : ∀ e : Fin 20, NodeHiding.y c e = NodeHiding.y c' e := fun e => h.y (e := 20) (by omega) e e.2
  simp only [NodeHiding.runc, nn, a, h.z (by omega), h.rr S (by omega), h.lam1 (by omega), h.η (by omega), h.α (by omega),
    h.αl (by omega), h.lam2 (by omega), h.ς (by omega), h.NN S P (by omega), ext_congr (h.y (e := 3) (by omega)),
    ext_congr (h.ℓ (e := 8) (by omega)), sumRun_congr _ _ _ 8 (h.ℓ (by omega)), sumRun_congr _ _ _ 6 (h.ϑ (by omega))]

theorem Ag.simv (h : Ag n c c') (q) : NodeHiding.part n (simv S P x c q) = NodeHiding.part n (simv S P x c' q) := by
  have w : 41 ≤ n → W1 S P c = W1 S P c' := fun l => by
    funext p; simp only [W1, h.lam3 l, h.W' S P (by omega), h.GG S (by omega)]
  refine Vw.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [NodeHiding.part, NodeHiding.simv, fill] <;> split_ifs with e <;>
    try with_reducible rfl
  · simp only [w e.ge, h.lam3 e.ge, h.runc S (by omega)]
  · simp only [w (by omega), h.lam3 (by omega), h.runc S (by omega), h 41 (by omega),
      eqn_congr (h.ϑ (e := 6) (by omega))]

theorem msgs_sim (q) (cs : List (Coin F)) (h : Ag cs.length (feed cs) c) :
    msgs (simP S P x q) cs = parts (simv S P x c q) cs.length := by
  induction cs with
  | nil => simp only [msgs, fed, simP, List.length_nil, parts]; rw [Ag.simv S (n := 0) h]
  | cons a cs ih =>
    have := ih fun j hj => ((feed_app [a] cs) j hj).symm.trans (h j (Nat.lt_succ_of_lt hj))
    simp only [msgs, fed, List.length_cons, parts] at this ⊢
    rw [this, simP, Ag.simv S h, List.length_cons]

theorem oo_mem (σ : Fin 52 → Fin 256 → K) (i : ℕ) : oo S (put σ 0) c i ∈
    AddSubgroup.closure {v | ∃ u j, 16 ≤ u ∧ u < 24 ∧ j < 208 ∧ v = mm c u j} := by
  unfold oo tot
  refine sum_mem fun u _ => sum_mem fun j _ => ?_
  beta_reduce
  by_cases a : 16 ≤ u ∧ u < 24
  · by_cases b : j < 208
    · unfold bit; split_ifs
      · rw [mul_one]; exact AddSubgroup.subset_closure ⟨u, j, a.1, a.2, b, rfl⟩
      · rw [mul_zero]; exact zero_mem _
    · rw [put, if_pos (by omega), nat_ge σ (by omega), nat_zero, bit_zero, mul_zero]; exact zero_mem _
  · rw [mm, if_neg a, zero_mul]; exact zero_mem _

theorem ff_mem (h : ∀ e, ϑ c e ∈ (ι).fieldRange) (p : ℕ) : ff W c p ∈ (ι).fieldRange := by
  unfold ff ext eqn
  refine sum_mem fun j _ => mul_mem (prod_mem fun i _ => add_mem (add_mem (one_mem _) (h i)) ?_) ⟨_, rfl⟩
  split_ifs; exacts [one_mem _, zero_mem _]

variable [Finite K] [Finite F]
theorem sim_law (hZ : P.Z) (h3 : SpanTest c) (h4 : FoldTest K c) {t} (ht : (c 41).t = some t) :
    (unif _).map (simv S P x c) = sampler S P x c t := by
  have l := h4.1
  have w : W1 S P c 96 ≠ 0 := by
    rw [W1, GG_off S c (by norm_num), add_zero, W'_96 S c hZ]
    exact mul_ne_zero l (mul_ne_zero (right_ne_zero_of_mul h3.1) fun e => h4.2 (.inl e))
  have u : (unif (Core K F × F)).map (fun q => (q.1.2, (simv S P x c q).f1)) = unif _ := by
    refine UnifGiven.unif (given_of_shift _ _ fun τ => ⟨((τ, 0), dot (W1 S P c) (nat τ) / lam3 c ^ 2), fun q =>
      ⟨add_zero _, ?_⟩⟩) (unif_of_shift _ fun τ => ⟨((0, τ), 0), fun _ => rfl⟩)
    simp only [simv, Prod.fst_add, Prod.snd_add, add_zero, funext (nat_add q.1.1 τ), dot_add, mul_add,
      mul_div_cancel₀ _ (pow_ne_zero 2 l), ← add_assoc, add_sub_add_right_eq_sub]
    exact add_right_comm ..
  have e : ∀ q, fill S P x c t ((simv S P x c q).f1, q.1.2) = simv S P x c q := fun q => by
    refine Vw.ext rfl rfl rfl ?_ rfl (by simp only [simv, ht, Option.elim_some])
    simp only [simv, fill]
    rw [_root_.funext (nat_add _ _), dot_add, dot_one]
    field_simp; ring
  rw [sampler, ← unif_bij (B := Core K F) Prod.swap_bijective, ← u]
  exact ext_E fun f => by simp only [E_map, Prod.swap, e]

theorem sim_pre [CharP F 2] (hZ : P.Z) (h : Sat S P x W) (cs : List (Coin F)) (g : InCut S cs) :
    (unif (Mask K F)).map (fun μ => msgs (prover S P W μ) cs) = (unif _).map fun q => msgs (simP S P x q) cs := by
  obtain ⟨c, ag, nx⟩ : ∃ c, Ag cs.length (feed cs) c ∧ ∀ j, cs.length ≤ j → (c j).a = 1 ∧ (c j).t ≠ none :=
    ⟨fun j => if j < cs.length then feed cs j else ⟨1, 0, some (Fin.castLEEmb (by norm_num [n0]))⟩,
      fun j l => (if_pos l).symm, fun j l => by simp only [if_neg (not_lt.mpr l)]; simp⟩
  replace g := ag.cut S g
  simp only [msgs_eq S P _ _ cs ag, msgs_sim S _ cs ag]
  generalize cs.length = n at g nx
  by_cases a : n < 33
  · have l : lam1 c ≠ 0 := if q : 23 ≤ n then g.2.1 q else by rw [lam1, (nx 22 (by omega)).1]; exact one_ne_zero
    have e : ∀ v : Vw K F, parts v n = parts ⟨v.m, 0, 0, 0, 0, 0⟩ n := fun v => parts_congr n fun i q => by
      simp only [part, if_neg (show i ≠ 33 by omega), if_neg (show i ≠ 40 by omega), if_neg (show i ≠ 41 by omega),
        if_neg (show i ≠ 42 by omega)]
    have := law_of' (fun m => parts (⟨m, 0, 0, 0, 0, 0⟩ : Vw K F) n) ((m_unif S (P := P) (W := W) c l).trans
      (unif_of_shift (fun q => (simv S P x c q).m) fun τ => ⟨((0, 0, τ, 0), 0), fun _ => rfl⟩).symm)
    simpa only [← e] using this
  have h3 := g.1.2.2.1 (not_lt.mp a)
  by_cases b : n < 40
  · have e : ∀ v : Vw K F, parts v n = parts ⟨v.m, v.s, 0, 0, 0, 0⟩ n := fun v => parts_congr n fun i q => by
      simp only [part, if_neg (show i ≠ 40 by omega), if_neg (show i ≠ 41 by omega), if_neg (show i ≠ 42 by omega)]
    have := law_of' (fun m => parts (⟨m.2, m.1, 0, 0, 0, 0⟩ : Vw K F) n) ((sm_unif S (P := P) (W := W) c h3).trans
      (unif_of_shift (fun q => ((simv S P x c q).s, (simv S P x c q).m))
        fun τ => ⟨((0, τ.1, τ.2, 0), 0), fun _ => rfl⟩).symm)
    simpa only [← e] using this
  have h4 : FoldTest K c := ⟨if q : 41 ≤ n then (g.1.2.2.2.1 q).1 else by
    rw [lam3, (nx 40 (by omega)).1]; exact one_ne_zero, g.2.2 (not_lt.mp b)⟩
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp
    (if q : 42 ≤ n then g.1.2.2.2.2 q else (nx 41 (by omega)).2 : (c 41).t ≠ none)
  exact law_of' (fun v => parts v n) ((view_law S c hZ h h3 h4 ht).trans (sim_law S hZ h3 h4 ht).symm)
end NodeHiding
