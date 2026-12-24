import Isa.AbiJobsSound
import Isa.RelocSound
import Isa.ReachLemmas
import Isa.Sym.RelSound
/-! # System V functions of public inputs -/
namespace Isa
open Core X86 Sym

/-- `WordSpec` for two parts that are known by relations. -/
def WordSpecR (w : Wiring) (P1 P2 : List W → Prop) (R1 R2 : List W → List W → Prop)
    (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  ∀ x1, P1 x1 ∧ ∀ y1, R1 x1 y1 → ∀ x2, (∀ i, (w.wires.getD i .any).Word x1 y1 (x2.getD i 0)) →
    P2 x2 ∧ ∀ y2, R2 x2 y2 → ∀ st, w.status.Word x2 y2 st → spec (cellBytes x1 [] w.ins) st (cellBytes x2 y2 w.outs)

def SysVPublicAt (env : Env) (p : Program) (g : Sig)
    (spec : List (List Byte) → W → List (List Byte) → Prop) (m r : Nat) : Prop :=
  ∀ s u, g.Pre env p s → (s.reg rsp).toNat % m = r →
    ∃ n s' tr, run env n u s = some (s', tr) ∧ g.Post s s' ∧
      spec (g.bufs false s.reg s.mem) (s'.reg rax) (g.bufs true s.reg s'.mem) ∧
      ∀ e ∈ tr, g.Safe env p s.reg e

namespace Abi

theorem sysVPublicAt_of_check {env p g spec m r c1 c2 P1 P2 R1 R2 n}
    (h1 : ValidR env p c1 P1 R1) (h2 : ValidR env p c2 P2 R2)
    (hc : abiCheck g p.data.length m r c1 c2 = true)
    (hw : WordSpecR (wiring g p.data.length c1 c2 n) P1 P2 R1 R2 spec) : SysVPublicAt env p g spec m r := by
  simp only [abiCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h8⟩, hen⟩, hex⟩, hr1⟩, hr2⟩, hp1⟩, hp2⟩, hal⟩, hd1⟩, hd2⟩, hpre1⟩, hpost1⟩, hpre2⟩, hpost2⟩, hret⟩, hrsp⟩, hsaved⟩, hclean⟩, hin⟩, hout⟩, hcount⟩ := hc
  intro s u hs hr
  have hc1 : Canon g p (fun a => !a.out) c1 := hr1
  have hc2 : Canon g p (fun a => a.out || !g.alias) c2 := hr2
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_append] at hal hpre1 hpost1 hpre2 hpost2 hsaved hclean
  have hl1 := layout hs hc1 (by simp_all) hr (fun a ha => by have := hal a (.inl ha); exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩)
  have hl2 := layout hs hc2 (by intro a b _ _ h; simpa using h) hr (fun a ha => by have := hal a (.inr ha); exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩)
  let β := beta env p.data.length g.stack (g.addrs s.reg)
  have hβ : β = beta env p.data.length g.stack (g.addrs s.reg) := rfl
  rw [← hβ] at hl1 hl2
  have hdata : DataIn p β s.mem := by
    intro j d hd o ho
    rw [addr, hβ, beta_data (lt_of_getElem? hd)]
    exact (hs.data j d hd).2.2.1 o ho
  -- the first part
  obtain ⟨x1, hx1⟩ := exists_inputs c1 hd1 (read g p.data.length β s)
  have hPre1 : c1.Pre env p β x1 s := by
    refine ⟨by rw [hen]; exact hs.rip, hdata, ?_⟩
    rintro ⟨P, v⟩ he
    obtain ⟨hok, hv | hv⟩ := hpre1 _ he
    · cases v <;> simp [Val.inp?] at hv
      exact is_of_read hc1 hok (hx1 _ _ he).symm
    · obtain ⟨l, v', h, -, h'⟩ := pre1_is hs (List.mem_of_elem_eq_true hv)
      cases h; exact h' _ _
  obtain ⟨hP1, hw⟩ := hw x1
  obtain ⟨n1, s1, t1, y1, hrun1, hPost1, hR1, hsafe1⟩ := h1 β x1 s u hl1 hPre1 hP1
  have hA0 : Agrees env g p.data.length β (read g p.data.length β s) s (g.atCall p.data.length) := by
    intro P _ _
    rcases atCall_cases g p.data.length P with h | ⟨v, hm, -, h⟩
    · rw [h]; rfl
    · obtain ⟨l, v', h1, -, h2⟩ := pre1_is hs hm
      cases h1; exact h _ _ _ [] [] _ (h2 _ _)
  have hown0 : ∀ Q, (g.atCall p.data.length Q).clean p.data.length = true → Q.own p.data.length = true := by
    intro Q hQ
    rcases atCall_cases g p.data.length Q with h | ⟨v, hm, -⟩
    · rw [h] at hQ; exact hQ
    · obtain ⟨l, v', h1, _⟩ := pre1_is hs hm
      cases h1; rfl
  have hA1 := agrees_after hc1 h8 hl1 hPost1 hA0 hown0 (fun e he => (hpre1 e he).1) hx1
  have hown1 : ∀ Q, (c1.after (g.atCall p.data.length) Q).clean p.data.length = true → Q.own p.data.length = true := by
    intro Q hQ
    unfold Contract.after at hQ
    split at hQ
    · rename_i v hv; exact (ownOk_of_false (hpost1 _ (lookup_mem hv))).1
    · exact hown0 Q hQ
  -- the second part
  obtain ⟨x2, hx2⟩ := exists_inputs c2 hd2 (read g p.data.length β s1)
  have hdata1 : DataIn p β s1.mem := by
    intro j d hd o ho
    have hm : (⟨j, 0, d.size, false⟩ : Region) ∈ c1.all p := by
      have := dataRegions_mem (k := 0) hd
      rw [Nat.zero_add] at this
      exact List.mem_append_left _ this
    rw [frame hl1 hPost1 hm ⟨rfl, by simp, ho⟩]
    · exact hdata j d hd o ho
    · intro v hv
      have := (ownOk_of_false (hpost1 _ hv)).1
      have := lt_of_getElem? hd
      simp [Place.own] at *; omega
  have hPre2 : c2.Pre env p β x2 s1 := by
    refine ⟨by have := hPost1.rip; rw [hex] at this; exact this, hdata1, ?_⟩
    rintro ⟨P, v⟩ he
    obtain ⟨hok, hv | ⟨⟨ho, hcl⟩, hv⟩⟩ := hpre2 _ he
    · cases v <;> simp [Val.inp?] at hv
      exact is_of_read hc2 hok (hx2 _ _ he).symm
    · apply is_of_read hc2 hok
      simp only at hv hcl
      cases v with
      | inp i => exact (hx2 _ _ he).symm
      | out j => simp [Contract.known, Known.clean] at hcl
      | any => trivial
      | low i hi =>
        have := hA1 P (ownOk_of ho hok) (by rw [← hv]; exact hcl)
        rw [← hv, ← known_low hA1 hown1 (fun e he => (hpre2 e he).1) hx2 hcl] at this; exact this
      | _ =>
        have := hA1 P (ownOk_of ho hok) (by rw [← hv]; exact hcl)
        rw [← hv] at this; exact this
  have hwire : ∀ i, (wire g p.data.length c1 c2 i).Word x1 y1 (x2.getD i 0) := by
    intro i
    unfold wire
    split
    · trivial
    · rename_i P hP
      have hm := placeOf_mem hP
      rw [hx2 P i hm]
      split
      · rename_i hcond
        split
        · rename_i v hv
          have hv := lookup_mem hv
          exact word_of_is (own_is hc1 h8 (ownOk_of_false (hpost1 _ hv)) (hPost1.places _ hv))
        · rename_i hn
          cases hv : c1.pre.lookup P with
          | none => trivial
          | some v =>
            have hv := lookup_mem hv
            rw [read_frame hc1 hl1 hPost1 (hpre1 _ hv).1 (lookup_none hn)]
            rcases (hpre1 _ hv).2 with h | h
            · cases v <;> simp [Val.inp?] at h
              exact (hx1 _ _ hv).symm
            · obtain ⟨l, v', h, -, h'⟩ := pre1_is hs (List.mem_of_elem_eq_true h)
              cases h; exact word_of_is (h' _ _)
      · trivial
  obtain ⟨hP2, hw⟩ := hw y1 hR1 x2 fun i => by
    by_cases hi : i < n
    · simpa [wiring, List.getD_eq_getElem?_getD, hi] using word_data (hwire i)
    · simp [wiring, List.getD_eq_getElem?_getD, hi, Val.Word]
  obtain ⟨n2, s2, t2, y2, hrun2, hPost2, hR2, hsafe2⟩ := h2 β x2 s1 (fun t => u (t + n1)) hl2 hPre2 hP2
  have hA2 := agrees_after hc2 h8 hl2 hPost2 hA1 hown1 (fun e he => (hpre2 e he).1) hx2
  have hreg : ∀ l, OwnOk g p.data.length (.reg l) := fun l => ⟨rfl, rfl⟩
  have hf := floor_toNat hs
  have hroom := hs.stackRoom
  have hfl : g.floor s.reg + BitVec.ofNat 64 g.stack = s.reg rsp := by rw [Sig.floor, BitVec.sub_add_cancel]
  refine ⟨n1 + n2, s2, _, run_append env n1 n2 u s s1 s2 _ _ hrun1 hrun2, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [known_is hA1 hown1 (fun e he => (hpre2 e he).1) hx2 (by rw [hret]; simp [Known.clean, Place.own]) hPost2.rip, hret]
    simp only [evalK, read, Mem.word, sz, ite_true, hβ, beta_stack]
    rw [show 8 * (g.stack / 8) = g.stack by omega, hfl]
    simp
  · have := hA2 (.reg rsp) (hreg _) (by rw [hrsp]; rfl)
    rw [hrsp] at this
    simp only [read, evalK, hβ, beta_stack] at this
    rw [this, ← hfl, BitVec.ofNat_add, BitVec.add_assoc]; rfl
  · intro l hl
    rcases hl with hl | hl
    rotate_left
    · have no : ∀ v, (Place.reg l, v) ∉ c1.post ++ c2.post := fun v hv => by
        have := List.all_eq_true.1 hcount _ hv
        exact absurd (of_decide_eq_true this) (Nat.not_lt.2 hl)
      rw [hPost2.regs l fun v hv => no v (List.mem_append_right _ hv),
        hPost1.regs l fun v hv => no v (List.mem_append_left _ hv)]
    rcases hsaved l hl with e | ⟨⟨hg, e0⟩, e⟩
    · have cl : (g.atCall p.data.length (.reg l)).clean p.data.length = true := by
        rcases atCall_cases g p.data.length (.reg l) with h | ⟨v, _, h, _⟩
        · rw [h]; rfl
        · exact h
      have := hA2 (.reg l) (hreg _) (by rw [e]; exact cl)
      rw [e] at this; exact this.trans (hA0 (.reg l) (hreg _) cl).symm
    · have := hA2 (.reg l) (hreg _) (by rw [e]; rfl)
      rw [e] at this
      subst e0
      exact this.trans (lowWith_small _ (hs.mxcsr.1 hg))
  · intro a
    rcases mem_post hc2 hl2 hPost2 a with e2 | e2
    · rw [e2]; exact mem_post hc1 hl1 hPost1 a
    · exact .inr e2
  · rw [bufs_eq (env := env) (p := p) (l := c1.pre) (x := x1) (y := []), bufs_eq (env := env) (p := p) (l := c2.post) (x := x2) (y := y2)]
    · apply hw y2 hR2
      apply word_data
      cases e : c2.post.lookup (.reg rax) with
      | none => trivial
      | some v => exact word_of_is (hPost2.places _ (lookup_mem e))
    · intro i a ha ho k j hj hk
      have hq := cells_all hout ha ho (show 8 * k < a.size by omega)
      cases e : c2.post.lookup (.cell (p.data.length + 1 + i) k) with
      | none => simp [e, Val.pure] at hq
      | some v =>
        rw [e] at hq
        obtain ⟨w, hv, hw⟩ := hPost2.places _ (lookup_mem e)
        have hok : Place.ok g p.data.length (fun a => a.out || !g.alias) (.cell (p.data.length + 1 + i) k) = true := by
          have : ¬ (p.data.length + 1 + i = p.data.length) := by omega
          simp [Place.ok, this, ha, ho]; omega
        rw [cellAt hc2 hok hw j hj (by rw [sz_arg ha]; exact hk), word_of_pure hv hq]; rfl
    · intro i a ha ho k j hj hk
      have hq := cells_all hin ha ho (show 8 * k < a.size by omega)
      cases e : c1.pre.lookup (.cell (p.data.length + 1 + i) k) with
      | none => simp [e, Val.inp?] at hq
      | some v =>
        rw [e] at hq
        cases v <;> simp [Val.inp?] at hq
        simp only [Option.getD_some, Val.word]
        rw [hx1 _ _ (lookup_mem e)]
        exact word_byte _ _ _ _ _ hj (by rw [sz_arg ha]; exact hk)
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact safe_of hs hc1 hl1 (hsafe1 e he)
    · exact safe_of hs hc2 hl2 (hsafe2 e he)

end Abi

theorem SysV.public {env p g spec} (h : SysV env p g spec) : SysVPublic env p g spec := fun s u hs => by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨n, s', a, b, c, d, _⟩ := h s u hs
  exact ⟨n, s', _, a, b, c, d⟩

theorem ValidR.noPub {env p c P R} (h : ValidR env p c P R) : ValidR env p { c with pub := [] } P R :=
  fun β x s u L pre px => by
    obtain ⟨n, s', tr, y, a, b, d⟩ := h β x s u ⟨L.data, L.nowrap, L.align, L.sep⟩ ⟨pre.rip, pre.data, pre.places⟩ px
    exact ⟨n, s', tr, y, a, ⟨b.rip, b.places, b.regs, b.mem⟩, d⟩

theorem ValidR.join {env p c P P' R R'} (h : ValidR env p c P R) (k : ValidR env p c P' R') :
    ValidR env p c (fun x => P x ∨ P' x) fun x y => P x ∧ R x y ∨ P' x ∧ R' x y := fun β x s u L pre px => by
  rcases px with px | px
  · obtain ⟨n, s', tr, y, a, b, r, d⟩ := h β x s u L pre px
    exact ⟨n, s', tr, y, a, b, Or.inl ⟨px, r⟩, d⟩
  · obtain ⟨n, s', tr, y, a, b, r, d⟩ := k β x s u L pre px
    exact ⟨n, s', tr, y, a, b, Or.inr ⟨px, r⟩, d⟩

namespace Reloc
theorem validR {e : Env} {p P : Program} {L : Reloc} (hl : Loaded e P) (h : L.ok p P = true) {c Q R}
    (hT : ValidR (L.env p e) p c Q R) : ValidR e P (L.contract c) Q R := by
  intro β x s u lay pre hq
  have dat : ∀ {j d}, p.data[j]? = some d → P.data[L.base j]? = some d := fun hd =>
    (data_at h (List.getElem?_eq_some_iff.1 hd).1).trans hd
  obtain ⟨n, s', tr, y, h1, h2, hR, h3⟩ := hT (fun b => β (L.base b)) x s u
    ⟨fun j d hd => lay.data _ d (dat hd), fun r hr => lay.nowrap _ (region_mem h hr),
      fun a ha => lay.align _ (List.mem_map_of_mem (f := fun a => (L.base a.1, a.2)) ha),
      fun r hr r' hr' hw hne => lay.sep _ (region_mem h hr) _ (region_mem h hr') hw fun q => hne (base_inj h q)⟩
    ⟨pre.rip, fun j d hd => pre.data _ d (dat hd), fun en he => (place_is h).1 (pre.places _ (List.mem_map_of_mem he))⟩ hq
  refine ⟨n, s', tr, y, run_eq hl h h1, ⟨val_is.2 h2.rip, fun en he => ?_, fun l hn => h2.regs l fun v hv => ?_, fun a => ?_⟩,
    hR, fun ev he => ?_⟩
  · obtain ⟨en', h4, rfl⟩ := List.mem_map.1 he
    exact (place_is h).2 (h2.places _ h4)
  · exact hn _ (List.mem_map_of_mem (f := L.entry) hv)
  · rcases h2.mem a with h4 | ⟨r, hr, hw, o, hh, ea, v, hv⟩
    · exact Or.inl h4
    · exact Or.inr ⟨_, List.mem_map_of_mem (f := L.region) hr, hw, o, ⟨rfl, hh.2⟩, ea, _,
        List.mem_map_of_mem (f := L.entry) hv⟩
  · rcases h3 ev he with h4 | ⟨r, hr, o, a1, a2, a3, a4⟩
    · exact Or.inl h4
    · exact Or.inr ⟨_, region_mem h hr, o, a1, a2, a3, a4⟩

end Reloc

end Isa
