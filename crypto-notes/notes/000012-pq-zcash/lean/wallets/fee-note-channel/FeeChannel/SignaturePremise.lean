import FeeChannel.ChannelWitness
/-! The signature premise on the tale. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
set_option maxRecDepth 100000
def pA : Quo Nat := ⟨1, [((cd 1).key, (cd 1).key + 1)], kF.o.H DomainTagNumber.hv [vr 1]⟩
def LgF := (taleF.lg.filter fun l => (pressF l).isSome).map pfOf
def VerF (y : Nat × Nat) : Prop := y.1 ≠ (cd 1).key ∨ ∃ x ∈ LgF, y ∈ x.2.2
def moreH := taleF.lg.flatMap callsF ++ polQ kF.o 1 1 pA
def DH := calls kF moreH taleF.toScn
def tH : BT Nat := eval% BT.of kF DH
/-- The signature premise (SgQ, Forged, hon_of) is met on the tale -/
theorem h1_ex : pA.au kF.o 1 = au 1 ∧ ¬ FeePay.Forged kF.o kF.P VerF LgF pA (bodies taleF.ch) ∧ ∃ Z lv vs, Cx kF.o kF.P DH ∧ (FF).Ok (SgQ kF.o 1 1 VerF DH) DH lv vs Z [] ∧
    Z.map (·.b) = bodies taleF.ch ∧ FeePay.Hon kF.o kF.P fb DH FF (SgQ kF.o 1 1 VerF DH) Z (au 1) := by
  obtain ⟨c, Z, zb, H, _⟩ := (bare_ex taleF_bare moreH).of_nc (BT.nc (t := tH) (by tale_decide [moreH]))
  have H' : (FF).Ok _ _ _ _ Z [] := H.fam c
  have k : (pA.au kF.o 1 == au 1 && root kF.o DomainTagNumber.kn 1 (pA.lv kF.o) != zero kF.o && DH.all (fun a => a.1 != DomainTagNumber.au || some a == (polQ kF.o 1 1 pA).head?) &&
    taleF.log.all fun e => e.1 != au 1 || LgF.any (·.2.2.contains ((cd 1).key, e.2))) = true := by tale_decide [DH, moreH, LgF]
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, all_eq_true, Bool.or_eq_true, any_eq_true, contains_iff_mem] at k
  obtain ⟨⟨⟨ea, nz⟩, one⟩, lg⟩ := k
  have nf : ¬ FeePay.Forged kF.o kF.P VerF LgF pA (bodies taleF.ch) := by
    rintro ⟨b, _, lo, hi, s, _, ne, _, e⟩
    obtain ⟨i, mi⟩ := exists_mem_of_ne_nil _ ne
    obtain ⟨y, ey, v, n⟩ := e i mi
    cases mem_singleton.1 (mem_of_getElem? ey)
    exact v.elim (· rfl) fun ⟨x, m, u⟩ => n x m u
  have sg : ∀ y ∈ taleF.log, SgQ kF.o 1 1 VerF DH y := fun y my p pc e => by
    have u := (one _ (pc (.head _))).resolve_left (· rfl)
    simp only [polQ, head?_cons, Option.some.injEq, Prod.mk.injEq, cons.injEq, true_and, and_true] at u
    have e1 : y.1 = au 1 := by rw [← e, ← ea]; exact congrArg (kF.o.H DomainTagNumber.au) (by rw [u.2.1, u.2.2]; exact congrArg (· :: _) u.1)
    obtain ⟨x, mx, w⟩ := (lg y my).resolve_left (· e1)
    have t : p.t = 1 := (c.num.pk u.1).1
    cases hk : p.ks with
    | nil => exact (nz (u.2.1.symm.trans (by simp [Quo.lv, hk, root]))).elim
    | cons a r => exact ⟨[0], by simp, by simp, by rw [t]; decide, fun i m => ⟨a, by cases mem_singleton.1 m; simp [hk],
        if q : a.1 = (cd 1).key then .inr ⟨x, mx, by rw [q]; exact w⟩ else .inl q⟩⟩
  have H2 : (FF).Ok (SgQ kF.o 1 1 VerF DH) DH _ _ Z [] := { H' with body := fun z m => let ⟨a, b⟩ := H'.body z m
    ⟨{ a with s := fun k l => let ⟨u, v, w⟩ := a.s k l; ⟨u, v, sg _ w⟩ }, b⟩ }
  have sb : moreH ⊆ DH := fun _ m => mem_append_left _ (mem_append_right _ m)
  refine ⟨ea, nf, Z, _, _, c, H2, zb, ea ▸ hon_of (d := 1) c (fun x m => ?_) (append_subset.1 sb).2 (fun z m => (H2.body z m).1) (zb ▸ nf)⟩
  obtain ⟨l, ml, rfl⟩ := mem_map.1 m
  obtain ⟨ml, p⟩ := mem_filter.1 ml
  obtain ⟨r, p⟩ := Option.isSome_iff_exists.1 p
  exact ⟨⟨_, none, r.1, r.2.1, by rw [pfOf, p]; exact p, fun _ _ _ _ => id⟩, fun _ q => sb (mem_append_left _ (mem_flatMap.2 ⟨l, ml, q⟩))⟩
#print axioms h1_ex
end LedgerRules.Safe.Demo
