import Counters.CallLocality
/-! Each algorithm of the scheme depends on ω only at the listed points -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {ω ω' : K Tag Nat → Nat} {b : Bool} {C : Pub (sig U)}
  {σ : Priv (sig U)} {L : Chain}
local notation "G" => sig U
local notation "E₀" => envR (U := U) S ω
local notation "E₁" => envR (U := U) S ω'
local notation "H₀" => Env.H (envR (U := U) S ω)
local notation "H₁" => Env.H (envR (U := U) S ω')
local notation "Ag" => Agree (Env.H (envR (U := U) S ω)) (Env.H (envR (U := U) S ω'))
local notation "SC" => scheme (U := U) P S R
variable (sk : ∀ a : Fin U, ω' (.atom (2 * a)) = ω (.atom (2 * a)))
section
include sk
theorem acct_loc {a ks} (h : Ag (acct E₀ a ks)) : KAg ((E₀).K a) ((E₁).K a) ks ∧ sigKey H₁ ((E₁).sk a) = sigKey H₀ ((E₀).sk a) ∧
    (∀ k ∈ ks, (Payee.addr a k).get E₁ = (Payee.addr a k).get E₀) ∧ acct E₁ a ks = acct E₀ a ks := by
  simp only [acct, List.cons_append, List.nil_append, ag_cons, ag_flat] at h
  obtain ⟨h4, h5, h3, hk⟩ := h
  have s : (E₁).sk a = (E₀).sk a := sk a
  have g : KAg ((E₀).K a) ((E₁).K a) ks := by
    show KAg (keys H₀ S ((E₀).sk a)) (keys H₁ S ((E₁).sk a)) ks
    simp only [KAg, keys, sigKey, s, cid, h4, h5, h3, true_and]; exact fun k m => ⟨(hk k m).1, (hk k m).2.1⟩
  refine ⟨g, by rw [s]; exact h5, fun k m => ?_, ?_⟩
  · have := Keys.loc (hk k m).2.2
    rw [Payee.get, (g.full m).1, this.1, this.2.2.pk]; rfl
  · simp only [acct, s, h4]
    exact congrArg _ (List.flatMap_congr fun k m => by rw [(g.full m).2, keys_eq (hk k m).2.2])
theorem keys_loc {w : Wal U} (h : Ag (w.keys E₀)) : w.idx E₁ = w.idx E₀ ∧ w.keys E₁ = w.keys E₀ ∧
    ∀ k ≤ w.n + 1, (Payee.addr w.a k).get E₁ = (Payee.addr w.a k).get E₀ ∧ ∀ N fs, Ag (((E₀).K w.a).calls H₀ k N fs) →
      ((E₁).K w.a).full H₁ k N = ((E₀).K w.a).full H₀ k N ∧ FullL H₀ H₁ (((E₀).K w.a).full H₀ k N) fs ∧
      (N.tri H₁).cm H₁ = (N.tri H₀).cm H₀ ∧ ((E₁).K w.a).calls H₁ k N fs = ((E₀).K w.a).calls H₀ k N fs := by
  obtain ⟨g, -, a, e⟩ := acct_loc sk h
  refine ⟨funext fun x => congrArg _ (List.map_congr_left fun k m => a k (by simp at m ⊢; omega)), e, fun k l => ?_⟩
  have m : k ∈ List.range (w.n + 2) := List.mem_range.2 (by omega)
  exact ⟨a k m, fun N fs c => ⟨by rw [(g.full m).1, (Keys.loc c).1], (Keys.loc c).2.2, (Keys.loc c).2.1,
    by rw [(g.full m).2, keys_eq c]⟩⟩
omit sk in
theorem idx_le' (w : Wal U) (a) : w.idx E₀ a ≤ w.n + 1 := List.idxOf_le_length.trans (by simp)
theorem take_loc {w x t tk B} (h : Ag (taker P E₀ L w x)) :
    (SC).take x ω' t L [(w, tk)] B = (SC).take x ω t L [(w, tk)] B ∧ taker P E₁ L w x = taker P E₀ L w x := by
  obtain ⟨i, e, g⟩ := keys_loc sk (ag_append.1 h).1
  obtain ⟨f, l, c, d⟩ := (g _ (idx_le' w x.1)).2 _ _ (ag_append.1 h).2
  refine ⟨?_, by rw [taker, e, i, d]; rfl⟩
  simp only [scheme, List.head?_cons, Option.bind_some, i, c]
  refine congrArg (·, _) (if_congr (and_congr_right' (and_congr_right' (and_congr_left' ?_))) rfl rfl)
  rw [Accept, f, l.pk, Credited, l.cm]
  exact and_congr_right' (and_congr_right' (forall₂_congr fun a m => by rw [l.nf _ (List.mem_map_of_mem m)]))
theorem prover_loc {y e} (d : e.dec = id) (c : 0 < e.q.c P) (h : Ag (prover P S E₀ L y e)) (a : Ag (anchors P H₀ (fullChain P L))) :
    release P S E₁ e y L = release P S E₀ e y L ∧ prover P S E₁ L y e = prover P S E₀ L y e ∧
    (build P H₁ (e.plan P E₁) 0 ((fullChain P L).take (P.L + 1 + y.r)) 0).vw =
      (build P H₀ (e.plan P E₀) 0 ((fullChain P L).take (P.L + 1 + y.r)) 0).vw := by
  obtain ⟨a', q, z, _⟩ := e; subst d
  obtain ⟨h0, h⟩ := ag_append.1 h
  simp only at h0 h c
  obtain ⟨g, sg, -, e⟩ := acct_loc sk h0
  have an := (anchors_loc a).1 (P.L + 1 + y.r)
  obtain ⟨co, r, pc⟩ := plan_more h an c
  have bl := build_loc h an c
  have pl : Entry.plan P E₁ ⟨a', q, z, id⟩ = Entry.plan P E₀ ⟨a', q, z, id⟩ :=
    (g.plan (sig := 0) (ℓ := 0) (fee := 0) (ch := [])).2.2.1.trans (plan_loc h)
  obtain ⟨k1, k2, -, k3⟩ := g.plan (P := P) (H := H₁) (z := z) (memo := q.text) (ch := fullChain P L) (ℓ := P.L + 1 + y.r)
    (fee := y.f) (sig := Entry.sig P S E₀ ⟨a', q, z, id⟩)
  simp only [planCalls, WForm.calls, ag_append] at h
  obtain ⟨⟨⟨⟨-, ou⟩, hi⟩, ru⟩, v, s⟩ := h
  have si : Entry.sig P S E₁ ⟨a', q, z, id⟩ = Entry.sig P S E₀ ⟨a', q, z, id⟩ := by
    rw [Entry.sig, pl, sg]; exact congrArg _ (Run.loc ru).msg
  refine ⟨?_, by rw [prover, e, si, k3, pc]; rfl, by rw [pl]; exact (congrArg WForm.vw bl :)⟩
  have f := WForm.locV v
  have out : Entry.out E₁ ⟨a', q, z, id⟩ = Entry.out E₀ ⟨a', q, z, id⟩ := funext fun i => by
    simp only [Entry.out, Entry.co, k1, k2, r]
    cases o : q.outs[i]?; rfl
    have l := (List.getElem?_eq_some_iff.1 o).1
    simp only [Option.map_some, co 2 _ (.inr (.inl (show _ ∧ _ ∧ _ ≤ q.ins.length + i ∧ _ by unfold Req.n; omega))),
      co 3 _ (.inr (.inl (show _ ∧ _ ∧ _ ≤ q.ins.length + i ∧ _ by unfold Req.n; omega)))]
    rw [(ag_cons.1 (ag_cons.1 (ag_cons.1 (ag_flat.1 ou (_, q.ins.length + i)
      (List.mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨by omega, by simpa using o⟩))).2).2).1]
  have chg : Entry.change P E₁ ⟨a', q, z, id⟩ y.f = Entry.change P E₀ ⟨a', q, z, id⟩ y.f := by
    simp only [Entry.change, Entry.eff, pl, Entry.co, k1, co 7 2 (by simp [Req.Uses])]
  simp only [release, moveR, List.getElem?_cons_zero, Option.bind_some, out, chg, pl, si, an.an]
  by_cases ru : Rules P (fullChain P L)
  swap; simp only [if_neg ru]
  have pv : prove P H₁ ((E₁).K a') (Entry.plan P E₀ ⟨a', q, z, id⟩) (Entry.sig P S E₀ ⟨a', q, z, id⟩) (fullChain P L) (P.L + 1 + y.r) y.f =
      prove P H₀ ((E₀).K a') (Entry.plan P E₀ ⟨a', q, z, id⟩) (Entry.sig P S E₀ ⟨a', q, z, id⟩) (fullChain P L) (P.L + 1 + y.r) y.f := by
    simp only [prove, Entry.plan, bl, an.an]
    refine if_congr (and_congr_right' (and_congr (forall₂_congr fun x m => ?_) (f.witV _))) rfl rfl
    rw [Accept, (g.full (List.mem_map_of_mem m)).1]; exact accept_loc ru (ag_flat.1 hi x m) fun _ => id
  simp only [if_pos ru, pv]
  cases hp : prove P H₀ _ _ _ _ _ _; rfl
  erw [Option.some.inj (Option.ite_none_right_eq_some.1 hp).2] at f v s
  simp only [f.tx]
  rw [List.filter_congr fun j m => decide_eq_decide.2 ((f.w (anchor P H₀ _) j (List.mem_range.1 m)).v (ag_cons.1 (ag_cons.1 (ag_append.1 v).1).2).1),
    List.filter_congr fun j m => decide_eq_decide.2 ((SWit.loc (ag_flat.1 s j m)).2 _ _)]
end
end PrivacyGame.Recursive
