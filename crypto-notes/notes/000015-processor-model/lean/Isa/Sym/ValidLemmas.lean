import Isa.Sym.Bytes
/-! # General rules for valid contracts -/
namespace Isa
open Core X86

/-- Another description of the function and a stronger assumption. -/
theorem Valid.mono {env p c f f' P P'} (h : Valid env p c f P) (hP : ∀ x, P' x → P x)
    (hf : ∀ x, P' x → f' x = f x) : Valid env p c f' P' := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun β x s u L pre px => ?_⟩
  rw [hf x px]; exact hT β x s u L pre (hP x px)

/-- The contract with one more assumption on an address. -/
def Contract.withAlign (c : Contract) (a : Nat × Nat × Nat) : Contract := { c with aligns := a :: c.aligns }

/-- Case distinction on the residue of a base modulo `m`: it is enough to treat the residues in `rs`
if the layout allows no others. -/
theorem Valid.residues {env p c f P} (b m : Nat) (rs : List Nat)
    (cover : ∀ β, Layout env p c β → (β b).toNat % m ∈ rs)
    (h : ∀ r ∈ rs, Valid env p (c.withAlign (b, m, r)) f P) : Valid env p c f P := by
  have : ∀ r, ∃ T : (Nat → W) → List W → List Event, r ∈ rs →
      ∀ β x s u, Layout env p (c.withAlign (b, m, r)) β → c.Pre env p β x s → P x →
      ∃ n s', run env n u s = some (s', T β (c.pub.map (x.getD · 0))) ∧ c.Post env p β x (f x) s s' ∧
        ∀ e ∈ T β (c.pub.map (x.getD · 0)), Event.Safe β (c.all p) e := by
    intro r
    by_cases hr : r ∈ rs
    · obtain ⟨T, hT⟩ := h r hr
      refine ⟨T, fun _ β x s u L pre px => ?_⟩
      obtain ⟨n, s', a1, a2, a3⟩ := hT β x s u L ⟨pre.rip, pre.data, pre.places⟩ px
      exact ⟨n, s', a1, ⟨a2.rip, a2.places, a2.regs, a2.mem⟩, a3⟩
    · exact ⟨fun _ _ => [], fun c => absurd c hr⟩
  obtain ⟨T, hT⟩ := Classical.axiomOfChoice this
  refine ⟨fun β => T ((β b).toNat % m) β, fun β x s u L pre px => ?_⟩
  refine hT _ (cover β L) β x s u ⟨L.data, L.nowrap, fun a ha => ?_, L.sep⟩ pre px
  rcases List.mem_cons.1 ha with rfl | ha
  · rfl
  · exact L.align a ha

/-- Case distinction on the public inputs. -/
theorem Valid.cases {env p c f P} {ι : Type} (pick : List W → ι)
    (h : ∀ i, Valid env p c f fun x => P x ∧ pick (c.pub.map (x.getD · 0)) = i) : Valid env p c f P := by
  obtain ⟨T, hT⟩ := Classical.axiomOfChoice h
  exact ⟨fun β y => T (pick y) β y, fun β x s u L pre px => hT _ β x s u L pre ⟨px, rfl⟩⟩

/-- `post'` says less than the postcondition of `c`: each entry is one of `c` or promises nothing, and
every place named by `c` is named. -/
def Contract.coarser (c : Contract) (post' : List (Place × Val)) : Bool :=
  post'.all (fun e => e.2 == .any || c.post.contains e) && c.post.all fun e => post'.any (·.1 == e.1)

theorem Valid.weaken {env p c f P} {post' : List (Place × Val)} (h : Valid env p c f P)
    (hc : c.coarser post' = true) : Valid env p { c with post := post' } f P := by
  obtain ⟨T, hT⟩ := h
  simp only [Contract.coarser, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem] at hc
  refine ⟨T, fun β x s u L pre px => ?_⟩
  obtain ⟨n, s', a1, a2, a3⟩ := hT β x s u ⟨L.data, L.nowrap, L.align, L.sep⟩ ⟨pre.rip, pre.data, pre.places⟩ px
  refine ⟨n, s', a1, ⟨a2.rip, fun e he => ?_, fun l hl => a2.regs l fun v hv => ?_, fun a => ?_⟩, a3⟩
  · rcases hc.1 e he with h1 | h1
    · obtain ⟨pl, v⟩ := e
      cases h1
      cases pl with
      | reg l => trivial
      | cell b k =>
        obtain ⟨w, hw⟩ := cellIs_exists β (c.all p) s'.mem b k
        exact ⟨w, trivial, hw⟩
    · exact a2.places e h1
  · obtain ⟨⟨q, v'⟩, h1, h2⟩ := hc.2 _ hv
    cases h2; exact hl v' h1
  · rcases a2.mem a with h1 | ⟨r, hr, hw, o, hh, ea, v, hv⟩
    · exact Or.inl h1
    · obtain ⟨⟨q, v'⟩, h1, h2⟩ := hc.2 _ hv
      cases h2
      exact Or.inr ⟨r, hr, hw, o, hh, ea, v', h1⟩

/-- Constant time as a statement on two runs: with the same addresses and public inputs the traces are equal. -/
theorem Valid.two_runs {env p c f P} (h : Valid env p c f P) {β x x' s t u u'} (L : Layout env p c β)
    (h1 : c.Pre env p β x s) (h2 : c.Pre env p β x' t) (p1 : P x) (p2 : P x')
    (pub : ∀ i ∈ c.pub, x.getD i 0 = x'.getD i 0) :
    ∃ n n' s' t' tr, run env n u s = some (s', tr) ∧ run env n' u' t = some (t', tr) ∧
      c.Post env p β x (f x) s s' ∧ c.Post env p β x' (f x') t t' := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨n, s', a1, a2, _⟩ := hT β x s u L h1 p1
  obtain ⟨n', t', b1, b2, _⟩ := hT β x' t u' L h2 p2
  rw [← List.map_congr_left pub] at b1
  exact ⟨n, n', s', t', _, a1, b1, a2, b2⟩

end Isa
