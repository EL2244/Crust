import Shared.Complexity.PolyTime.Calculus.Coded
import Shared.Probability.Basic
import Shared.Probability.Concentration.Chernoff

/-!
# Serving requests from a pool of samples (Section 5.3)

Independent samples are sorted into lists by a key, and each request for a key takes the next sample from that list.
Unless a list runs out, the answers are independent samples, each conditioned on having the requested key.

The reduction does this twice. It finds the new samples by their first position, and it picks out the trials that
accept.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Finset Real

variable {α β ι κ : Type} [DecidableEq β] [Fintype ι] [Coded ι] [DecidableEq ι] [Fintype κ] [Coded κ] {c : ℕ} [NeZero c]

/-- The `j`-th request for a key is served by the `j`-th sample that has this key, if there is one. -/
def server (keys : κ → β) (requests : ι → β) (q : ι) : Option κ :=
  (sorted {i | keys i = requests q})[(sorted {q' | requests q' = requests q}).idxOf q]?

/-- The answers to the requests, from a pool that has `c` samples for each request. -/
def serve (key : α → β) (pool : ι × Fin c → α) (requests : ι → β) (q : ι) : α :=
  pool ((server (fun i => key (pool i)) requests q).getD (q, 0))

/-- Some key is requested more often than it occurs. -/
def RunsOut (keys : κ → β) (requests : ι → β) : Prop := ∃ b, #{i | keys i = b} < #{q | requests q = b}

/-- If no list runs out, then every request gets a sample of its own, with the right key. -/
theorem exists_server {keys : κ → β} {requests : ι → β} (enough : ¬RunsOut keys requests) :
    ∃ σ : ι → κ, Function.Injective σ ∧ ∀ q, server keys requests q = some (σ q) ∧ keys (σ q) = requests q := by
  have waiting (q : ι) : q ∈ sorted {q' | requests q' = requests q} := by simp
  have early (q : ι) :
      (sorted {q' | requests q' = requests q}).idxOf q < (sorted {i | keys i = requests q}).length := by
    refine (List.idxOf_lt_length_of_mem (waiting q)).trans_le ?_
    rw [length_sorted, length_sorted]
    exact not_lt.1 fun lt => enough ⟨_, lt⟩
  have served (q : ι) : ∃ i, server keys requests q = some i ∧ keys i = requests q :=
    ⟨_, List.getElem?_eq_getElem (early q), (mem_filter.1 (mem_sorted.1 (List.getElem_mem (early q)))).2⟩
  choose σ spec using served
  refine ⟨σ, fun q q' same => ?_, spec⟩
  have key : requests q' = requests q := by rw [← (spec q).2, ← (spec q').2, same]
  have eq := (spec q).1.trans (same ▸ (spec q').1.symm)
  simp only [server, key] at eq
  exact (List.idxOf_inj (waiting q)).1 ((List.getElem?_inj (early q) (nodup_sorted _)).1 eq)

/-- **The answers are independent conditional samples, unless a list runs out.** We may draw the keys first. They decide
who is served by whom, and the rest of each sample is still fresh. -/
theorem close_serve (L : Law α) (key : α → β) (requests : ι → β) :
    Close ((L.iid (ι × Fin c)).pr fun pool => RunsOut (fun i => key (pool i)) requests)
      ((L.iid (ι × Fin c)).map fun pool => serve key pool requests) (Law.pi fun q => L.cond (key · = requests q)) := by
  let K := (L.map key).iid (ι × Fin c)
  have keysFirst : L.iid (ι × Fin c) = K.bind fun keys => Law.pi fun i => L.cond (key · = keys i) := by
    rw [← Law.pi_bind (fun _ => L.map key) fun _ b => L.cond (key · = b), Law.map_bind_cond]
  have short : ((L.iid (ι × Fin c)).pr fun pool => RunsOut (fun i => key (pool i)) requests) =
      K.pr fun keys => keys ∈ K.support → RunsOut keys requests := by
    rw [K.pr_congr_support (F := (RunsOut · requests)) fun keys mem => forall_prop_of_true mem]
    simp only [K, Law.iid, Law.pi_map, Law.pr_map]
  rw [short, keysFirst, Law.bind_map, ← K.bind_const (Law.pi fun q => L.cond (key · = requests q))]
  refine Close.of_bad K fun keys good => ?_
  obtain ⟨mem, enough⟩ := Classical.not_imp.1 good
  obtain ⟨σ, injective, spec⟩ := exists_server enough
  have fresh := Law.pi_map_comp (fun i => L.cond (key · = keys i)) injective
  simp only [fun q => (spec q).2] at fresh
  refine Eq.trans (Law.map_congr_support _ fun pool drawn => funext fun q => ?_) fresh
  have hasKey (i) : key (pool i) = keys i :=
    have possible : 0 < L.pr (key · = keys i) := Law.mass_pos (μ := L.map key) (Law.mem_support_pi.1 mem i)
    ((Law.mem_support_cond possible).1 (Law.mem_support_pi.1 drawn i)).2
  simp only [serve, hasKey, (spec q).1, Option.getD_some]

/-- **Enough trials accept.** If eight times as many are expected to accept as are needed, then the first ones that do
are independent samples, conditioned on acceptance. -/
theorem close_serve_accepted (L : Law α) (accepts : α → Bool) (often : 8 ≤ c * L.pr (accepts · = true)) :
    Close (exp (-Fintype.card ι)) ((L.iid (ι × Fin c)).map fun pool => serve accepts pool fun _ => true)
      ((L.cond (accepts · = true)).iid ι) := by
  have nonneg : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have chernoff := (L.subPoisson_count_iid (univ : Finset (ι × Fin c)) (accepts · = true)).half
    (M := Fintype.card ι * 8) (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left often nonneg) (by linarith)
  rw [mul_div_cancel_right₀ _ (by norm_num)] at chernoff
  refine (close_serve L accepts fun _ => true).mono (le_trans (Law.pr_mono _ fun pool ⟨b, few⟩ => ?_) chernoff)
  cases b
  · simp at few
  · have : (#{i | accepts (pool i) = true} : ℝ) ≤ Fintype.card ι := Nat.cast_le.2 (few.le.trans (card_le_univ _))
    linarith

variable {Ω R : Type} [Fintype R] [Coded R] [DecidableEq R] [Nonempty R] {n : ℕ}

omit [Coded ι] [Coded R] [NeZero c] in
/-- **The requests are spread evenly.** Independent trials make `|R|` requests each, and every single request is for a
uniform key, as is every sample. Then a pool with `4 |R|` samples for each request rarely runs out. -/
theorem pr_runsOut_le (L : Law α) (key : α → Fin n) (ν : Law Ω) (request : Ω → R → Fin n)
    (large : 4 * Fintype.card R ≤ c) (uniformKey : ∀ b, L.pr (key · = b) = 1 / n)
    (uniformRequest : ∀ q b, ν.pr (request · q = b) = 1 / n) :
    (((ν.iid ι).prod (L.iid ((ι × R) × Fin c))).pr fun p =>
        RunsOut (fun i => key (p.2 i)) fun q : ι × R => request (p.1 q.1) q.2) ≤
      n * (2 * exp (-(Fintype.card ι / n / 3))) := by
  refine (Law.pr_exists_le_card_mul_const _ fun b => ?_).trans_eq (by rw [Fintype.card_fin])
  have one : (1 : ℝ) ≤ Fintype.card R := Nat.one_le_cast.2 Fintype.card_pos
  have nonneg : (0 : ℝ) ≤ Fintype.card ι / n := by positivity
  obtain ⟨Λ, eq⟩ : ∃ Λ : ℝ, Λ = Fintype.card R * (Fintype.card ι / n) := ⟨_, rfl⟩
  have le : Fintype.card ι / n ≤ Λ := eq ▸ le_mul_of_one_le_left nonneg one
  have le' : Λ ≤ Fintype.card R * Λ := le_mul_of_one_le_left (nonneg.trans le) one
  -- Fewer than `2 Λ` trials ask for the key `b`, and more than `2 |R| Λ` samples have it.
  have demand := (ν.subPoisson_count_iid (univ : Finset ι) fun ω => ∃ q, request ω q = b).twice (M := Λ)
    ((mul_le_mul_of_nonneg_left (ν.pr_exists_le_card_mul_const fun q => (uniformRequest q b).le)
      (Nat.cast_nonneg _)).trans_eq (by rw [eq, card_univ]; ring)) (nonneg.trans le)
  have supply :=
    (L.subPoisson_count_iid (univ : Finset ((ι × R) × Fin c)) (key · = b)).half (M := 4 * Fintype.card R * Λ)
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast large : (4 * Fintype.card R : ℝ) ≤ c) (nonneg.trans le)).trans_eq
      (by simp only [eq, uniformKey, card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring)) (by linarith)
  rw [← (ν.iid ι).prod_map_fst (L.iid ((ι × R) × Fin c)), Law.pr_map] at demand
  rw [← (ν.iid ι).prod_map_snd (L.iid ((ι × R) × Fin c)), Law.pr_map] at supply
  rw [two_mul]
  refine (Law.pr_le_add _ fun p short => ?_).trans
    (add_le_add (demand.trans (exp_le_exp.2 (by linarith))) (supply.trans (exp_le_exp.2 (by linarith))))
  have requests : #{q : ι × R | request (p.1 q.1) q.2 = b} ≤ #{τ | ∃ q, request (p.1 τ) q = b} * Fintype.card R :=
    (card_le_card fun q mem => mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, q.2, (mem_filter.1 mem).2⟩, mem_univ q.2⟩).trans
      (card_product ..).le
  have cast := (Nat.cast_le (α := ℝ)).2 (short.le.trans requests)
  rw [Nat.cast_mul] at cast
  exact (le_total ..).imp_right fun few => by linarith [mul_le_mul_of_nonneg_right few (zero_le_one.trans one)]

/-- So trials that share one pool behave like independent trials that are given conditional samples. -/
theorem close_serve_trials (L : Law α) (key : α → Fin n) (ν : Law Ω) (request : Ω → R → Fin n)
    (large : 4 * Fintype.card R ≤ c) (uniformKey : ∀ b, L.pr (key · = b) = 1 / n)
    (uniformRequest : ∀ q b, ν.pr (request · q = b) = 1 / n) :
    Close (n * (2 * exp (-(Fintype.card ι / n / 3))))
      ((ν.iid ι).bind fun ω => (L.iid ((ι × R) × Fin c)).map fun pool τ =>
        (ω τ, fun q => serve key pool (fun q => request (ω q.1) q.2) (τ, q)))
      ((ν.bind fun ω => (Law.pi fun q => L.cond (key · = request ω q)).map fun answers => (ω, answers)).iid ι) := by
  have each (ω : ι → Ω) := (close_serve (c := c) L key fun q : ι × R => request (ω q.1) q.2).map
    fun answers τ => (ω τ, fun q => answers (τ, q))
  convert (Close.bind_ex (ν.iid ι) each).mono
    (pr_runsOut_le (ι := ι) L key ν request large uniformKey uniformRequest) using 1
  · rfl
  rw [Law.iid, Law.pi_bind]
  refine Law.bind_congr _ fun ω => ?_
  rw [Law.pi_map, Law.pi_uncurry]
  rfl

end GoldreichFromLpn
