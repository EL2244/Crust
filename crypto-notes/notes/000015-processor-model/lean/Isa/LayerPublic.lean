import Isa.LayerSound
import Isa.Reach
/-! # A function of public words, as a relational contract -/
namespace Isa
open Core X86 Sym Abi

/-- The words of the output buffers, followed by `rax` if `status`, stand in the relation `R` to those of the input buffers. -/
def Relates (status : Bool) (R : List W → List W → Prop) (ins : List (List Byte)) (st : W) (outs : List (List Byte)) : Prop :=
  R (ins.flatMap wordsOf) (outs.flatMap wordsOf ++ if status then [st] else [])

theorem SysVPublic.validR {env p g status R} (h : SysVPublic env p g (Relates status R)) (hg : g.onWords = true)
    (hf : ∀ x y, R ((List.range (g.places p.data.length false).length).map (x.getD · 0)) y → R x y) :
    ValidR env p (g.contract p.data.length status) (fun _ => True)
      (fun x y => R (x.take (g.places p.data.length false).length) y) := by
  simp only [Sig.onWords, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨hcl, hal⟩, h6⟩, h8⟩, h0⟩, hsz⟩ := hg
  generalize hnD : p.data.length = nD at hf ⊢
  intro β x s u L pre _
  have rRet0 : (⟨nD, g.stack, g.stack + 8, false⟩ : Region) ∈ g.regions2 nD := by simp [Sig.regions2, Sig.stackRegions]
  have rStk0 : (⟨nD, 0, g.stack, true⟩ : Region) ∈ g.regions2 nD := by simp [Sig.regions2, Sig.stackRegions]
  have rArg0 : ∀ i a, g.args[i]? = some a → (⟨nD + 1 + i, 0, a.size, a.out⟩ : Region) ∈ g.regions2 nD :=
    fun i a ha => List.mem_append_right _ (mem_argRegions.2 ⟨i, a, ha, by simp [hal], rfl⟩)
  have up : ∀ {r}, r ∈ g.regions2 nD → r ∈ (g.contract nD status).all p := List.mem_append_right _
  have rRet := up rRet0
  have rStk := up rStk0
  have rArg := fun i a ha => up (rArg0 i a ha)
  have rDat : ∀ j d, p.data[j]? = some d → (⟨j, 0, d.size, false⟩ : Region) ∈ (g.contract nD status).all p :=
    fun j d hd => List.mem_append_left _ (by simpa using Abi.dataRegions_mem (k := 0) hd)
  have p1 : ∀ e ∈ g.pre1 nD, Place.Is env β ((g.contract nD status).all p) x [] s e :=
    fun e he => pre.places e (List.mem_append_left _ he)
  have hrsp : s.reg rsp = addr β nD g.stack := p1 _ (List.mem_cons_self ..)
  have harg : ∀ i, i < g.args.length → s.reg (argReg i) = β (nD + 1 + i) := fun i hi => by
    have := p1 (.reg (argReg i), .ptr (nD + 1 + i) 0)
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
    simpa [Place.Is, Val.Is] using this
  have nw := L.nowrap _ rRet
  simp only at nw
  have vrsp : (s.reg rsp).toNat = (β nD).toNat + g.stack := by rw [hrsp]; exact addr_val (by omega)
  have hfl : g.floor s.reg = β nD := by rw [Sig.floor, hrsp, addr, BitVec.add_sub_cancel]
  have hlt : ∀ {i a}, g.args[i]? = some a → i < g.args.length := fun h => lt_of_getElem? h
  have hs : g.Pre env p s := by
    refine ⟨pre.rip, ?_, ⟨by simp [hcl], fun v hv => ?_⟩, by omega, fun j d hd => ?_, fun i a ha => ?_⟩
    · have := L.align _ (List.mem_cons_self ..)
      simp only at this; omega
    · exact ⟨p1 (.reg Loc.mxcsr, .c v) (by simp [Sig.pre1, hv]), fun k hk => p1 (.reg (Loc.k 0), .c k) (by simp [Sig.pre1, hv, hk])⟩
    · obtain ⟨e, al⟩ := L.data j d hd
      have hj : j < nD := hnD ▸ lt_of_getElem? hd
      rw [← e, hfl]
      refine ⟨al, L.nowrap _ (rDat j d hd), pre.data j d hd, ?_, fun i a ha ho => ?_⟩
      · have := L.sep _ rStk _ (rDat j d hd) rfl (by simp; omega)
        simp only [Apart] at *; omega
      · have := L.sep _ (rArg i a ha) _ (rDat j d hd) ho (by simp; omega)
        rw [harg i (hlt ha)]; simp only [Apart] at *; omega
    · rw [harg i (hlt ha), hfl]
      refine ⟨L.nowrap _ (rArg i a ha), ?_, fun j b hb hne ho _ => ?_⟩
      · have a1 := L.sep _ rStk _ (rArg i a ha) rfl (by simp; omega)
        have a0 := (hsz a (List.mem_of_getElem? ha)).2
        split
        · rename_i ho
          have a2 := L.sep _ (rArg i a ha) _ rRet ho (by simp; omega)
          simp only [Apart] at *; omega
        · simp only [Apart] at *; omega
      · have := L.sep _ (rArg i a ha) _ (rArg j b hb) ho (by simp; omega)
        rw [harg j (hlt hb)]; simp only [Apart] at *; omega
  obtain ⟨n, s', tr, hrun, post, spec, safe⟩ := h s u hs
  have hsz' : ∀ a ∈ g.args, a.size % 8 = 0 ∧ a.size < 2 ^ 64 := fun a ha => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    have a1 := L.sep _ rStk _ (rArg i a hi) rfl (by simp; omega)
    have a2 := L.nowrap _ (rArg i a hi)
    have := hsz a ha
    simp only at a1 a2; omega
  -- an input is the word in its cell
  have cell : ∀ {b k r w}, r ∈ (g.contract nD status).all p → r.base = b → r.lo ≤ 8 * k → 8 * k + 8 ≤ r.hi →
      CellIs β ((g.contract nD status).all p) s.mem b k w → w = rd s.mem β b (8 * k) 8 := by
    intro b k r w hr e1 e2 e3 hc
    refine eq_of_bytes _ _ fun j hj => ?_
    rw [byteOf_rd _ _ _ _ _ _ hj (Nat.le_refl _), hc r hr j hj ⟨e1, by omega, by omega⟩]
  have inp : ∀ P i, (g.places nD false ++ [Place.cell nD (g.stack / 8)])[i]? = some P → x.getD i 0 = cellWord β s.mem P := by
    intro P i hP
    have := pre.places (P, .inp i) (List.mem_append_right _ (List.mem_map.2 ⟨(P, i), zipIdx_mem.2 hP, rfl⟩))
    rcases List.mem_append.1 (List.mem_of_getElem? hP) with hm | hm
    · obtain ⟨i', a, k, ha, _, hk, rfl⟩ := mem_places hm
      obtain ⟨w, e, hc⟩ := this
      exact (show w = _ from e).symm.trans (cell (rArg i' a ha) rfl (by simp) (by simp only; omega) hc)
    · cases List.mem_singleton.1 hm
      obtain ⟨w, e, hc⟩ := this
      exact (show w = _ from e).symm.trans (cell rRet rfl (by simp only; omega) (by simp only; omega) hc)
  rw [Relates, bufs_words _ _ hsz' harg, bufs_words _ _ hsz' harg] at spec
  have hx : (g.places nD false).map (cellWord β s.mem) =
      (List.range (g.places nD false).length).map ((x.take (g.places nD false).length).getD · 0) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < (g.places nD false).length := by simpa using h1
    have := inp (g.places nD false)[i] i (by rw [List.getElem?_append_left hi]; simp)
    simp only [List.getElem_map, List.getElem_range, ← this, List.getD_eq_getElem?_getD, List.getElem?_take, hi, ite_true]
  rw [hx] at spec
  replace rel := hf _ _ spec
  generalize spec : ((g.places nD true).map (cellWord β s'.mem) ++ if status = true then [s'.reg rax] else []) = y at rel
  have within : ∀ {a b n}, Within a (β b) n → ∃ o, o < n ∧ a = addr β b o := by
    intro a b n ⟨h1, h2⟩
    refine ⟨a.toNat - (β b).toNat, by omega, BitVec.eq_of_toNat_eq ?_⟩
    have := a.isLt
    rw [addr_val (by omega)]; omega
  refine ⟨n, s', tr, y, hrun, ⟨?_, fun e he => ?_, fun l hl => post.saved l ?_, fun a => ?_⟩, rel, fun e he => ?_⟩
  · show s'.rip = x.getD _ 0
    rw [post.rip, inp (.cell nD (g.stack / 8)) _ (by simp), hrsp, word_eq_rd, cellWord, show 8 * (g.stack / 8) = g.stack by omega]
    rfl
  · simp only [Sig.contract, List.mem_append, List.mem_cons, List.mem_map] at he
    rcases he with (⟨⟨P, j⟩, hm, rfl⟩ | rfl | ⟨l, _, rfl⟩) | ⟨k, _, rfl⟩
    · have hm := zipIdx_mem.1 hm
      by_cases hj : j < (g.places nD true).length
      · rw [List.getElem?_append_left hj] at hm
        obtain ⟨i, a, k, ha, _, hk, rfl⟩ := mem_places (List.mem_of_getElem? hm)
        refine ⟨rd s'.mem β (nD + 1 + i) (8 * k) 8, getD_words spec ?_,
          fun _ _ j hj _ => (byteOf_rd _ _ _ _ _ _ hj (Nat.le_refl _)).symm⟩
        rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map, hm]; rfl
      · rw [List.getElem?_append_right (by omega)] at hm
        cases status
        · simp at hm
        · have hj0 : j - (g.places nD true).length = 0 := by
            have := lt_of_getElem? hm; simpa using this
          rw [hj0] at hm
          cases hm
          refine getD_words spec ?_
          rw [List.getElem?_append_right (by simp; omega), List.length_map, hj0]; rfl
    · show s'.reg rsp = _
      rw [post.rsp, hrsp, addr, BitVec.ofNat_add, BitVec.add_assoc]; rfl
    · trivial
    · obtain ⟨w, hw⟩ := cellIs_exists β ((g.contract nD status).all p) s'.mem nD k
      exact ⟨w, trivial, hw⟩
  · refine Classical.byContradiction fun hn => ?_
    have hn1 : l ∉ g.saved := fun c => hn (.inl c)
    have hn2 : l < Loc.count := Nat.lt_of_not_le fun c => hn (.inr c)
    by_cases c1 : l = rsp
    · subst c1; exact hl _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    by_cases c2 : status = true ∧ l = rax
    · refine hl (.out (g.places nD true).length) (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨(.reg l, (g.places nD true).length), zipIdx_mem.2 (by simp [c2.1, c2.2]), rfl⟩)))
    · refine hl .any (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨l, List.mem_filter.2 ⟨List.mem_range.2 hn2, ?_⟩, rfl⟩))))
      cases status <;> simp_all
  · rcases post.mem a with h1 | h1 | ⟨i, b, hb, ho, h1⟩
    · exact .inl h1
    · obtain ⟨o, ho, rfl⟩ := within (hfl ▸ h1)
      exact .inr ⟨_, rStk0, rfl, o, ⟨rfl, by simp, ho⟩, rfl, .any, List.mem_append_right _
        (List.mem_map.2 ⟨o / 8, List.mem_range.2 (by omega), rfl⟩)⟩
    · obtain ⟨o, hlo, rfl⟩ := within (harg i (hlt hb) ▸ h1)
      have hm : Place.cell (nD + 1 + i) (o / 8) ∈ g.places nD true := by
        have := (hsz b (List.mem_of_getElem? hb)).1
        simp only [Sig.places, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range]
        exact ⟨(b, i), ⟨zipIdx_mem.2 hb, by simp [ho]⟩, o / 8, by simp only; omega, rfl⟩
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
      exact .inr ⟨_, rArg0 i b hb, ho, o, ⟨rfl, by simp, hlo⟩, rfl, .out j, List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨(_, j), zipIdx_mem.2 (by rw [List.getElem?_append_left (lt_of_getElem? hj)]; exact hj), rfl⟩))⟩
  · have inside : ∀ (r : Region), r ∈ (g.contract nD status).all p → (β r.base).toNat + r.lo ≤ e.addr.toNat →
        e.addr.toNat + e.size ≤ (β r.base).toNat + r.hi → (e.isStore = true → r.w = true) →
        Event.Safe β ((g.contract nD status).all p) e := by
      intro r hr h1 h2 h3
      refine .inr ⟨r, hr, e.addr.toNat - (β r.base).toNat, by omega, by omega, BitVec.eq_of_toNat_eq ?_, h3⟩
      have := e.addr.isLt
      rw [addr_val (by omega)]; omega
    rcases safe e he with h1 | h1 | ⟨i, a, ha, h1, h2⟩ | ⟨h2, h1 | ⟨j, d, hd, h1⟩⟩
    · exact .inl h1
    · rw [hfl] at h1; exact inside _ rStk h1.1 h1.2 fun _ => rfl
    · rw [harg i (hlt ha)] at h1; exact inside _ (rArg i a ha) h1.1 h1.2 h2
    · rw [vrsp] at h1; exact inside _ rRet h1.1 (by simp only; omega) (by simp [h2])
    · rw [← (L.data j d hd).1] at h1; exact inside _ (rDat j d hd) h1.1 h1.2 (by simp [h2])

end Isa
