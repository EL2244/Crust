import MaskedHiding.SimulatorCallLists
import MaskedHiding.BackwardQueryDefs
/-! Call counts: the reductions, the bound on col, Sim's calls. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding Adv Seeded

section
variable {Ω Pt Pd Val Rq Rc NS NF Wd In Dg D D₁ Ws Sl Z α : Type} [Finite NS] [Finite NF] [Finite Wd]
  [Nonempty Wd] [Finite Dg] [Finite In] [Finite D₁] [Nonempty D₁] [Finite Ws] [Nonempty Ws]
  [Finite Sl] [Nonempty Sl]

omit [Finite In] [Finite Sl] [Nonempty Sl] in
/-- each of the three reductions in prfs makes at most N calls to its oracle -/
theorem seeded_reductions (g : Seeded Ω Pt Val Rq Rc NS NF Wd In Dg (D₁ × Sl))
    (G : Wd → Wd → Dg → D₁ × Ws) (st : Ws → Sl) {N : ℕ} (hN : ∀ ω, (g.A ω).Reqs N) :
    (∃ F, Computes N F fun H : NS × Wd × Dg → D₁ × Ws =>
      (unif (NF → Wd)).bind fun κ' => g.on (tab st (Function.curry H) fun n => keyF G (κ' n))) ∧
    (∃ F, Computes N F fun H : NF × Wd × Dg → D₁ × Ws =>
      (unif (NS → Wd × Dg → D₁ × Ws)).bind fun ΦS => g.on (tab st ΦS (Function.curry H))) ∧
    ∃ F, Computes N F fun Ψ => (unif ((NS ⊕ NF) × Wd × Dg → D₁)).bind fun Φ => g.on fun i => (Φ i, Ψ i) := by
  refine ⟨Comp.coin _ fun κ => Comp.coin _ fun ω => ?_, Comp.coin _ fun Φ => Comp.coin _ fun ω => ?_,
    Comp.coin _ fun Φ => Comp.coin _ fun ω => red_comp (g.h ω)
      (fun q => .inl (g.name q, g.o q, g.dg ω (g.inp q)))
      (fun q y => g.att ω (g.inp q) (Φ (g.name q, g.o q, g.dg ω (g.inp q)), y)) _ N (hN ω)⟩
  · convert red_comp (g.h ω) (fun q => (g.name q).map (fun n => (n, g.o q, g.dg ω (g.inp q)))
      fun n => keyF G (κ n) (g.o q, g.dg ω (g.inp q))) (fun q y => g.att ω (g.inp q) (y.1, st y.2)) _ N (hN ω)
      using 5 with H q
    simp only [Seeded.tab]; cases g.name q <;> rfl
  · convert red_comp (g.h ω) (fun q => ((g.name q).map (fun n => Φ n (g.o q, g.dg ω (g.inp q)))
      fun n => (n, g.o q, g.dg ω (g.inp q))).swap) (fun q y => g.att ω (g.inp q) (y.1, st y.2)) _ N (hN ω)
      using 5 with H q
    simp only [Seeded.tab]; cases g.name q <;> rfl

omit [Nonempty Wd] [Finite Dg] in
/-- col ≤ (C + cN)² p / 2.  H is the uniform table at the points Pd of digest calls; ω holds all else.
A digest takes c calls (Dt), a collision of digests is one of two such calls, and attempts do not
read Pd otherwise. -/
theorem seeded_wi_col [Finite Pd] [Finite Val] [Nonempty Val] [Finite D] [Nonempty D] (ν : Law Ω)
    (A : Ω → Adv Pt Val Rq Rc Bool) (ρ : Ω → Pt → Pd ⊕ Val) (name : Rq → NS ⊕ NF) (o : Rq → Wd)
    (inp : Rq → In) (Dt : In → Adv Pd Val Empty Empty Dg) (att : Ω → In → D → Rc) (π : Val → Z)
    {p : ℝ} (p0 : 0 ≤ p) (hp : ∀ z, ((unif Val).Pr fun y => π y = z) ≤ p) {c C N : ℕ}
    (hD : ∀ i, (Dt i).Calls c) (hE : ∀ ω, (A ω).Early C 0) (hN : ∀ ω, (A ω).Reqs N)
    (hc : ∀ H i i', i ≠ i' → (Dt i).eval H Empty.elim = (Dt i').eval H Empty.elim →
      ∃ x ∈ (Dt i).called H Empty.elim, ∃ x' ∈ (Dt i').called H Empty.elim, x ≠ x' ∧ π (H x) = π (H x')) :
    Seeded.col ⟨ν.bind fun ω => (unif (Pd → Val)).map fun H => (ω, H), fun ω => A ω.1,
      fun ω x => Sum.elim ω.2 id (ρ ω.1 x), name, o, inp, fun ω i => (Dt i).eval ω.2 Empty.elim,
      fun ω => att ω.1⟩ ≤ (C + N * c) ^ 2 / 2 * p := by
  simp only [Seeded.col, E_bind, E_map, Pr]
  refine E_le _ fun ω => ?_
  rw [E_comm]
  refine E_le _ fun F => ?_
  obtain ⟨l, hl, m⟩ := game_alg (ρ ω) (fun q => att ω (inp q) (F (name q, o q, inp q))) (fun q => Dt (inp q))
    (fun q => hD _) C (A ω) 0 N (hE ω) (hN ω)
  have := birthday π p0 hp hl
  simp only [Pr, E_ret, Nat.sub_zero, Nat.cast_add, Nat.cast_mul] at this
  refine le_trans (E_mono _ fun H => ?_) this
  split_ifs with u v
  · exact le_rfl
  · obtain ⟨q, mq, q', mq', -, -, n, e⟩ := u
    obtain ⟨x, mx, x', mx', r⟩ := hc H _ _ n e
    exact (v ⟨x, x', m H q mq x mx, m H q' mq' x' mx', r⟩).elim
  · norm_num
  · exact le_rfl

omit [Finite In] in
/-- the same bound for the col of seeded_wi_classical, when digest calls have their own points Pd -/
theorem seeded_wi_col_rom {Po Tag : Type} [Finite Pd] [Finite Po] [Finite Tag] [Finite Val] [Nonempty Val]
    [Finite In] (g : Rom (Pd ⊕ Po) Val Rq Rc NS NF Wd In Dg Tag) (Dt : In → Adv Pd Val Empty Empty Dg)
    (att : (Po → Val) → In → (Tag → Val) → Rc) (ha : ∀ H, g.att H = att fun x => H (.inr x))
    (hd : ∀ H i, g.dg H i = (Dt i).eval (fun x => H (.inl x)) Empty.elim) (π : Val → Z)
    {p : ℝ} (p0 : 0 ≤ p) (hp : ∀ z, ((unif Val).Pr fun y => π y = z) ≤ p) {c C N : ℕ}
    (hD : ∀ i, (Dt i).Calls c) (hE : g.A.Early C 0) (hN : g.A.Reqs N)
    (hc : ∀ H i i', i ≠ i' → (Dt i).eval H Empty.elim = (Dt i').eval H Empty.elim →
      ∃ x ∈ (Dt i).called H Empty.elim, ∃ x' ∈ (Dt i').called H Empty.elim, x ≠ x' ∧ π (H x) = π (H x')) :
    g.seeded.col ≤ (C + N * c) ^ 2 / 2 * p := by
  refine le_trans (le_of_eq ?_) (seeded_wi_col (unif ((Wd × Wd × Dg × Tag → Val) × (Po → Val))) (fun _ => g.A)
    (fun ω => Sum.elim (fun m => .inr (ω.1 m)) (Sum.map id ω.2)) g.name g.o g.inp Dt (fun ω => att ω.2) π p0 hp hD
    (fun _ => hE) (fun _ => hN) hc)
  simp only [Seeded.col, Rom.seeded, E_bind, E_map, E_unif_prod, ha, hd]
  refine E_congr _ fun Hm => ?_
  rw [← E_unif_equiv (Equiv.sumArrowEquivProdArrow Pd Po Val).symm, E_unif_prod, E_comm]
  refine E_congr _ fun Ho => E_congr _ fun Hd => ?_
  have : (fun x => Sum.elim Hd id (Sum.elim (fun m => .inr (Hm m)) (Sum.map id Ho) x))
      = Sum.elim Hm ((Equiv.sumArrowEquivProdArrow Pd Po Val).symm (Hd, Ho)) := by
    funext x; rcases x with x | x | x <;> rfl
  rw [this]; rfl
end

/-- hS of the extraction theorems.  Sim's calls are those of its column hashes, first state, absorbed words and
shown record, and at most w i nonces at step i.  The protocol may read H on the other tags, as in squeezing long
coins: its columns, messages, nonce rule and early tests after given answers take cd calls, and all else is as in I₀. -/
theorem extraction_sim_calls {X P0 Val Nn Sn St Wd Rc : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
    [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)] [Finite Val] [Nonempty Val]
    (I : (P0 → Val) → ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
    (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc) (x : X)
    (I₀ : Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x)) {ch ci ca co cd : ℕ} {w : ℕ → ℕ} :
    let I' := fun H : Pts P0 St Wd Sn Nn → Val => I fun p => H (.inl p)
    let K' := fun H : Pts P0 St Wd Sn Nn → Val => K (fun p => H (.inl p)) x
    (∀ H0, I H0 x = I₀.over (I H0 x)) →
    (∀ j a, ∃ F, Computes ch F fun H => ret ((K' H).h j a)) → (∃ F, Computes ci F fun H => ret (K' H).init) →
    (∀ T d ms o, ∃ F, Computes ca F fun H => ret ((K' H).ab T d ms o)) →
    (∀ r, ∃ F, Computes co F fun H => ret ((K' H).out r)) →
    (∀ y ω cs, ∃ F, Computes cd F fun H =>
      ret (((I' H x).Ps y).col ω, ((I' H x).Ps y).view ω cs, (I' H x).pass cs, (I' H x).go cs)) →
    (∀ i, ∃ l : List Nn, l.length ≤ w i ∧ ∀ ν, I₀.cap i ν → ν ∈ l) →
    ∀ s, ∃ F, Computes (co + ∑ i ∈ range I₀.n, (w i + ca + 2 * cd) + ci + Fintype.card (J x) * ch + 2 * cd) F
      fun H => simL (I' H) K H s x :=
  fun hI hh hi ha ho hd hw s => sim_comp I K x I₀ hI hh hi ha ho hd hw s

/-- A count of calls to H holds as well on a table with inverse points, read at its forward points: this gives hS and
hV of extraction_inverse_long. -/
theorem calls_forward {Pt Val α : Type} [LinearOrder Pt] (y₀ : Val) {c : ℕ} {f : (Pt → Val) → Law α} :
    let fw := fun (E : Pt ⊕ Val → Val ⊕ Option Pt) p => (E (.inl p)).elim id fun _ => y₀
    (∀ H, fw (ext H) = H) ∧ ((∃ F, Computes c F f) → ∃ F, Computes c F fun E => f (fw E)) :=
  ⟨fun _ => rfl, fun h => Comp.via Sum.inl (Sum.elim id fun _ => y₀) h⟩

/-- col' for leaves (ι injective), classical: F is adversary and Sim with Q calls (extraction_bound), the
verifier finds its points with c' calls, chains have at most n steps -/
theorem extraction_col {X P0 Pf Id Val Nn Sn St Wd Rc : Type} [LinearOrder Nn] {W Ω Msg J A V Z : X → Type}
    [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)]
    [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]
    (I : (P0 → Val) → ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
    (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
    (Vf : (P0 → Val) → X → Pf → Ver Val Nn Wd) (nxt : Val → St) (ι : (P0 → Val) → X → Id)
    (hι : ∀ H, Function.Injective (ι H)) {p : ℝ} (p0 : 0 ≤ p)
    (hp : ∀ z, ((unif Val).Pr fun y => nxt y = z) ≤ p)
    (𝒜 : Adv (Pts P0 St Wd Sn Nn) Val X Rc (X × Pf)) {Q N n c' : ℕ} (hN : 𝒜.Reqs N) (hn : ∀ H0 x, (I H0 x).n ≤ n)
    (hV : ∀ o, ∃ F, Computes c' F fun H => ret ((List.range (I (fun p => H (.inl p)) o.1).n).map fun j =>
      vpt (I fun p => H (.inl p)) K Vf (fun p => H (.inl p)) o (vans (I fun p => H (.inl p)) K Vf H o j))) :
    let run := fun H => 𝒜.playS (fun s => rdH H s.1.1) (simL (I fun p => H (.inl p)) K H) ((fun _ => none, []), [])
    (∃ F, Computes Q F run) →
    ((unif _).E fun H => (run H).Pr fun r => Col (I fun p => H (.inl p)) K Vf nxt ι H r.1 r.2)
      ≤ (Q + c' + (N + 1) * n) ^ 2 / 2 * p := by
  intro run ⟨F, hF⟩
  choose G hG using hV
  have := birthday nxt p0 hp (hF.1.seq fun a => (hG a.1).1.seq fun vs =>
    (calls_list (((a.2.1.2 ++ vs).take ((N + 1) * n)).map Sum.inr)).mono ((N + 1) * n) (by simp))
  refine le_trans (E_mono _ fun H => ?_) (this.trans (le_of_eq (by push_cast; ring)))
  simp only [← hF.2 H, Pr, E_bind, E_map, E_ret]
  refine E_mono' _ fun r m => ?_
  refine le_trans (E_const (G r.1.1 H) _).ge (E_mono' _ fun v mv => ?_)
  have e := supp_ret ((hG _).2 H ▸ w_map_ne Prod.fst mv)
  have l := playS_len _ _ (fun s => s.1.2.length) n (fun s q a m => (simL_len _ K H s q a m).trans
    (Nat.add_le_add_left (hn _ q) _)) 𝒜 N _ r.1 hN (by have := w_map_ne Prod.fst m; rwa [hF.2 H] at this)
  have := hn (fun p => H (.inl p)) r.1.1.1
  rw [List.take_of_length_le (by simp [← e, Nat.add_mul] at l ⊢; omega)]
  split_ifs with u w
  · exact le_rfl
  · rcases u with ⟨x, x', a, b, ne, z⟩ | ⟨x, -, x', -, ne, z⟩
    · refine (w ⟨.inr x, .inr x', ?_, ?_, by simpa using ne, z⟩).elim
      · rcases a with a | ⟨j, lt, rfl⟩
        · simp [a]
        · simp only [← e, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr (Or.inr ⟨_, Or.inr ⟨j, lt, rfl⟩, rfl⟩)
      · rcases b with a | ⟨j, lt, rfl⟩
        · simp [a]
        · simp only [← e, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr (Or.inr ⟨_, Or.inr ⟨j, lt, rfl⟩, rfl⟩)
    · exact (ne (hι _ z)).elim
  · norm_num
  · exact le_rfl
end MaskedHiding.HidingStatements
