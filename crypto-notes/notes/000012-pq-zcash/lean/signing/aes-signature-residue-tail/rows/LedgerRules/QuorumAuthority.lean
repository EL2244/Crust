import LedgerRules.GameFreeEnd
import LedgerRules.SafeDevice
import LedgerRules.QuorumRowsSound
/-! Authority on a witnessed chain, for any Sg; for t of n rows. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)}
  {z : WB W} {a : AP W} {K : PK W} {r d : Nat} {alg : U}
/-- A spend of a note under K's address has Sg for K's au on the message of its cell; every device run on that message
    was under that au, showed this note, and its display is what the bundle does. -/
theorem Fam.authority (c : Cx o P D) (h : F.B Sg D z) (m : a ∈ F.sps z) (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) :
    ∃ k < z.c, ∃ lo hi : U, (lo ≤ .ofNat k ∧ .ofNat k < hi) ∧ Sg (K.au, msgOf (val o) P (z.b.m o P) lo hi) ∧
      ∀ au q ks, Dev o P D au q ks → q.tau = none → q.msg o P = msgOf (val o) P (z.b.m o P) lo hi →
        au = K.au ∧ q.hd = z.b.toHd ∧ a.note o P ∈ q.acts true ∧ Shown o (F.at' z.t) z q := by
  have c' := cx (F := F) c z.t
  obtain ⟨m, s⟩ := mem_filter.1 m
  obtain ⟨k, m, y⟩ := h.ap m
  refine ⟨k, y.lt, _, _, (h.s k y.lt).1.rng, c'.owner h y.lt m s kc pk ▸ (h.s k y.lt).2.2, fun au q ks v t e => ?_⟩
  have v := c'.dev c v
  obtain ⟨hd, g⟩ := c'.press_range h v y.lt t e
  exact ⟨c'.press_owner h v hd g m s kc pk, hd, (c'.shown h v hd).spend g m s, c'.shown h v hd⟩

variable (o d alg) in
/-- calls of a witness's rows; of a policy -/
def rowsQ : List (Ro W) → List (Call W)
  | hd :: l => (DomainTagNumber.au, (val o).pk (hd.ns.headD 0) (algW alg) (.ofNat d) 0 :: hd.ws) :: rowC o l
  | [] => []
variable (o d alg) in
def polQ (p : Quo W) : List (Call W) := (DomainTagNumber.au, [(val o).pk p.t (algW alg) (.ofNat d) 0, root o DomainTagNumber.kn d (p.lv o), p.hv]) ::
  (treeC o (zero o) DomainTagNumber.kn d (p.lv o) ++ p.ks.map fun k => (DomainTagNumber.kl, [k.1, k.2]))
/-- max(1, t) distinct places of p have Q -/
def Met (p : Quo W) (Q : W → Prop) : Prop :=
  ∃ s : List Nat, s.Nodup ∧ s ≠ [] ∧ p.t.toNat ≤ s.length ∧ ∀ i ∈ s, ∃ k, p.ks[i]? = some k ∧ Q k.1
theorem Met.imp {p : Quo W} {Q Q'} (h : Met p Q) (g : ∀ k, Q k → Q' k) : Met p Q' :=
  let ⟨s, a, b, c, e⟩ := h; ⟨s, a, b, c, fun i m => (e i m).imp fun _ x => ⟨x.1, g _ x.2⟩⟩
variable (o d alg) in
/-- Ver: (key, message) has a signature that verifies -/
def SgQ (Ver : W × W → Prop) (D : List (Call W)) (x : W × W) : Prop :=
  ∀ p : Quo W, polQ o d alg p ⊆ D → p.au o d alg = x.1 → Met p fun k => Ver (k, x.2)
theorem true_quorum (c : Cx o P D) (rl : r < 2 ^ 64) {Ver x w l} (h : R o P Hs (quorum r d alg) (.s x) (.s w) = some l)
    (v : ∀ y ∈ l, Ver y) (cs : rowsQ o d alg w.auth ⊆ D) : True1 o P Hs (quorum r d alg) (SgQ o d alg Ver D) (.s x, .s w) := by
  refine ⟨Option.isSome_of_eq_some h, ?_⟩
  rintro _ _ ⟨⟩ ⟨⟩ p pc e
  simp only [R, c.ok.on, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at h
  obtain ⟨⟨⟨_, sh⟩, ok⟩, rfl⟩ := h
  have mt := (S_ok c.ok.on ok).met
  simp only [polQ, cons_subset, append_subset] at pc
  cases g : w.auth with
  | nil => rw [g] at sh; cases sh
  | cons hd l =>
    rw [g] at sh mt cs v; rw [← show _ = w.au from e] at mt
    obtain ⟨s, a, b, t, u⟩ := quorum_sound c.num c.nc rl sh (fun y m => by simpa [c.ok.on] using all_eq_true.1 mt y m) pc.1 pc.2.1
      (fun k m => pc.2.2 (mem_map_of_mem m)) (cs (.head _)) fun _ m => cs (.tail _ m)
    exact ⟨s, a, b, t, fun i m => (u i m).imp fun _ x => ⟨x.1, v _ x.2⟩⟩

end LedgerRules.Safe
#print axioms LedgerRules.Safe.Fam.authority
#print axioms LedgerRules.Safe.true_quorum
