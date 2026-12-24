import MainLines.Joined
/-! The two games, written out. A change that makes Sup or Thf smaller, or that shows the adversary less, breaks one
of these statements. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
namespace TapeTheorems.Witness
open Ledger Approver

section supply
variable {Hash : Type} {L : Ledger Hash}
theorem note_hashes (o : L.Note) : o.cm = L.h (.c2 (L.h (.c3 o.ak o.nk), o.v, o.rc)) ∧ o.α = L.h (.c4 o.nk o.cm o.ι) ∧
    o.y = L.h (.c5 o.ak o.α) ∧ o.nf = L.cut (L.h (.c6 o.y)) := ⟨rfl, rfl, rfl, rfl⟩
theorem spend_iff (tx : L.Tx) (w : L.SpendWit) : Spend tx w ↔ tx.nfs = w.ins.map (·.1.nf) ∧
    (∀ e ∈ w.ins, e.1.ι < 2 ^ L.depth ∧ e.2.length = L.depth ∧ climb L.h .c7 e.1.cm e.1.ι e.2 = tx.rt) ∧
    tx.cms = w.outs.map (fun z => L.h (.c2 z)) ∧
    ((w.ins.map (·.1.v)).sum : ℕ) = (((w.outs.map (·.2.1)).sum : ℕ) : ℤ) + tx.vstar := Iff.rfl
/-- The validator accepts whatever passes its four tests, and a block may end at any time. -/
theorem accepts : Accepted (L := L) [] [[]] ∧
    (∀ txs snaps, Accepted (L := L) txs snaps → Accepted txs (txs.flatMap (·.cms) :: snaps)) ∧
    ∀ txs snaps (t : L.Tx) lv, Accepted txs snaps → lv ∈ snaps → t.rt = L.tnode lv L.depth 0 → t ∉ txs →
      (txs.flatMap (·.nfs) ++ t.nfs).Nodup → (txs.flatMap (·.cms) ++ t.cms).length ≤ 2 ^ L.depth →
      Accepted (txs ++ [t]) snaps :=
  ⟨.init, fun _ _ => .block, fun _ _ t lv a m r => .tx t a ⟨lv, m, r⟩⟩
theorem sup_iff {S : Sys} {t : Tree S.Query S.Ans} {G : Game S t} {L : Ledger S.Hash} (P : Supply G L) (H : t.Run) :
    P.Sup H ↔ G.Acc H ∧ Accepted (P.txs H) (P.snaps H) ∧
      (((P.claims H).map (·.ι)).Nodup ∧ ∀ o ∈ P.claims H,
        ((P.txs H).flatMap (·.cms))[o.ι]? = some o.cm ∧ o.nf ∉ (P.txs H).flatMap (·.nfs)) ∧
      - ((P.txs H).map (·.vstar)).sum < (((P.claims H).map (·.v)).sum : ℕ) := Iff.rfl

/-- A ledger whose hash is constant. -/
abbrev flat : Ledger Unit := ⟨Unit, Unit, Unit, Unit, Unit, fun _ => (), id, 0⟩
/-- With a collision, Sup occurs although the spend has a witness: a note issued at 1 is claimed at 2. -/
theorem inflated : Spend (L := flat) ⟨(), [], [()], -1, ()⟩ ⟨[], [((), 1, ())]⟩ ∧
    Ledger.Sup (L := flat) [⟨(), [], [()], -1, ()⟩] [[]] [⟨(), (), 2, (), 0⟩] :=
  ⟨⟨rfl, nofun, rfl, rfl⟩, .tx _ .init ⟨_, List.mem_cons_self, rfl⟩ List.not_mem_nil List.nodup_nil le_rfl,
    ⟨List.nodup_singleton _, fun _ h => List.mem_singleton.mp h ▸ ⟨rfl, List.not_mem_nil⟩⟩, by decide⟩
end supply

section theft
variable {S : Sys} [Fintype S.Nonce] [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {L : Ledger S.Hash}
  (A : Approver S L) {U : ℕ} (E : Claim S L U → Prop) (k : Fin U → L.Key) (rev : List (Fin U))
  (lg : List ((L.Tx × ℕ) × L.Note))
/-- The event at the end: the ledger is accepted, Derive finds g = 0 with the record's link and challenge in every
round, the named input carries the nullifier of a note of key j, j was not revealed and the request was not logged. -/
theorem play_done (c : Claim S L U) : A.play E k (.done c) rev lg = .done fun tb =>
    (c.ok ∧ ∀ i ≤ (S.iop A.id).last, tb (Sys.Proof.q {c.π with id := A.id} i) = some (none, c.π.lk i, c.π.ρ i)) ∧
    ((A.stmt c.π.x).1 ∈ c.txs ∧ c.o.ak = L.h (.c1 (k c.j)) ∧
      (A.stmt c.π.x).1.nfs[(A.stmt c.π.x).2]? = some c.o.nf ∧ c.j ∉ rev ∧ (A.stmt c.π.x, c.o) ∉ lg) ∧ E c := by
  have ds : ∀ i, (A.appr c).ds i = Sys.Proof.ds {c.π with id := A.id} i := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg (List.cons _) ih
  have q : ∀ i, (A.appr c).q i = Sys.Proof.q {c.π with id := A.id} i := fun i => by
    cases i <;> exact congrArg (Sys.Query.mk _ _ _ · _) (ds _)
  refine congrArg _ (funext fun tb => propext (and_congr_left' (and_congr_right' ?_)))
  simp only [Sys.Proof.trace, List.forall_mem_map, List.mem_range, Nat.lt_succ_iff, q]
  rfl
/-- Reveal returns the key and marks it; only Reveal does. -/
theorem play_reveal (j nx) : A.play E k (.reveal j nx) rev lg = A.play E k (nx (k j)) (j :: rev) lg := rfl
/-- Approve passes the key, the statement and the note to the prover, logs that request alone, and returns the
prover's answer. -/
theorem play_approve (j x) (o : L.Note) (nx) (h : o.ak = L.h (.c1 (k j))) : A.play E k (.approve j x o nx) rev lg =
    .approve ⟨(k j, x, o), h⟩ fun r => A.play E k (nx r) rev ((A.stmt x, o) :: lg) := dif_pos h
/-- A refusal is seen, and changes neither log. -/
theorem play_refused (j x) (o : L.Note) (nx) (h : o.ak ≠ L.h (.c1 (k j))) :
    A.play E k (.approve j x o nx) rev lg = A.play E k (nx none) rev lg := dif_neg h
theorem play_other (q nx n μ nx') : A.play E k (.query q nx) rev lg = .query q (fun a => A.play E k (nx a) rev lg) ∧
    A.play E k (.coin n μ nx') rev lg = .coin n μ fun i => A.play E k (nx' i) rev lg := ⟨rfl, rfl⟩
/-- The honest prover draws its coins from the key, and returns the transcript, all the leaves, and the columns that
the last challenge names, with their salts. -/
theorem honest_answer (e : A.prover.Req) (tb kont) : A.prover.real none e tb kont =
    (A.coins e.1.1 e.1.2.1 e.1.2.2).E fun r => (Law.pi fun _ : Fin (S.iop A.id).ℓ => A.sl).E fun s =>
      A.prover.loop e.1.2.1 none (fun _ _ ρ => ρ) (fun _ => A.msg r)
        (fun tb z => kont tb (z.map fun z => (z.1, fun p => S.h (S.leaf (s p, A.f r p)),
          fun p => if p.val ∈ (S.iop A.id).pos z.2 then some (A.f r p, s p) else none))) A.cap
        ⟨0, .first (A.y e.1.2.2) (A.root fun p => S.h (S.leaf (s p, A.f r p))), [], none, []⟩ tb := by
  simp only [Prover.real, Prover.cols, apply_ite (Option.map _), Option.map_some, Option.map_none]
  rfl
/-- One try of the honest prover: draw a nonce, ask the query, and go on to the next round if g = 0 and it does not refuse the challenge. -/
theorem honest_try (P : Prover S) (x msg kont n) (st : P.St) (tb : P.Table) :
    P.loop x none (fun _ _ ρ => ρ) msg kont (n + 1) st tb = (P.nl st.i n).E fun ν =>
      let ds := S.D P.id st.i (st.τ ν) :: st.ds
      let q : S.Query := ⟨P.id, st.i, x, ds, st.lk⟩
      let go (a : P.Full) (tb : P.Table) : ℝ :=
        if ¬ (a.1 = P.zero ∧ ¬ P.no (st.c.map Prod.fst) a.2.2) then P.loop x none (fun _ _ ρ => ρ) msg kont n st tb
        else if h : st.i < (S.iop P.id).last then P.loop x none (fun _ _ ρ => ρ) msg kont n ⟨.succ ⟨st.i, h⟩,
          .next (st.τ ν) (msg ⟨st.i, h⟩ st.c a.2.2), ds, some a.2.1, (a.2.2, msg ⟨st.i, h⟩ st.c a.2.2) :: st.c⟩ tb
        else kont tb (some (st.τ ν, a.2.2))
      (tb q).elim ((P.full q).E fun a => go a (Function.update tb q (some a))) (go · tb) := by
  have e : ∀ a : P.Full, (if P.Pass st.c a then (a.1, a.2.1, a.2.2) else a) = a := fun a => ite_self _
  simp only [Prover.loop, ne_eq, not_true_eq_false, false_and, if_false, ite_not, e]
  simp only [Prover.Pass]
  congr! <;> congr
/-- The adversary shares the oracle's table with the honest prover. -/
theorem shared_table (P : Prover S) (impl q nx e nx') (tb : P.Table) :
    P.val 1 impl (.query q nx) tb = (tb q).elim
      ((P.full q).E fun a => P.val 1 impl (nx a) (Function.update tb q (some a))) (fun a => P.val 1 impl (nx a) tb) ∧
    P.val 1 impl (.approve e nx') tb = impl e tb (fun tb r => P.val 1 impl (nx' r) tb) ∧
    ∀ ev, P.val 1 impl (.done ev) tb = ind (ev tb) := ⟨rfl, rfl, fun _ => one_mul _⟩
/-- The keys are uniform, the adversary starts from their digests, and the table and the logs start empty. -/
theorem real_eq [Fintype L.Key] [Nonempty L.Key] (F : (Fin U → S.Hash) → A.Foe U) : A.real E F =
    (Law.uniform (Fin U → L.Key)).E fun k =>
      A.prover.val 1 (A.prover.real none) (A.play E k (F fun j => L.h (.c1 (k j))) [] []) fun _ => none := by
  refine Eq.trans ?_ ((Fintype.equivFin (Fin U → L.Key)).symm.sum_comp _)
  simp only [real, whole, Prover.val, Law.E, Law.uniform, Fintype.card_fin]
  rfl
end theft
end TapeTheorems.Witness
