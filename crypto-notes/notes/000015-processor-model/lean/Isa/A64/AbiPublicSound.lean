import Isa.A64.AbiPublic
import Isa.A64.LayerSound
import Isa.AbiJoinSound
/-! # Soundness of the checks of `AbiPublic.lean` (the proofs of `ReachAbi.lean`, `LayerPublic.lean` and `AbiJoinSound.lean`, for this standard) -/
namespace Isa.A64
open Isa Core X86 Sym Abi

theorem public_of_check {env p g spec m r c1 c2 P1 P2 R1 R2 n}
    (h1 : ValidR env p c1 P1 R1) (h2 : ValidR env p c2 P2 R2)
    (hc : abiCheck g p.data.length m r c1 c2 = true)
    (hw : WordSpecR (wiring g p.data.length c1 c2 n) P1 P2 R1 R2 spec) :
    ∀ s u, Pre env p g s → (s.reg spLoc).toNat % m = r →
      ∃ n s' tr, run env n u s = some (s', tr) ∧ Post g s s' ∧
        spec (bufs g false s.reg s.mem) (s'.reg ret) (bufs g true s.reg s'.mem) ∧ ∀ e ∈ tr, Safe env p g s.reg e := by
  simp only [abiCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h8⟩, hen⟩, hex⟩, hr1⟩, hr2⟩, hp1⟩, hp2⟩, hal⟩, hd1⟩, hd2⟩, hpre1⟩, hpost1⟩, hpre2⟩, hpost2⟩, hret⟩, hrsp⟩, hsaved⟩, hclean⟩, hin⟩, hout⟩, hcount⟩ := hc
  intro s u hs hr
  have hc1 : Canon g p (fun a => !a.out) c1 := hr1
  have hc2 : Canon g p (fun a => a.out || !g.alias) c2 := hr2
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_append] at hal hpre1 hpost1 hpre2 hpost2 hsaved hclean
  have hl1 := layout hs hc1 (by simp_all) hr (fun a ha => by
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hal a (.inl ha); exact ⟨h1, h2, h3, h4⟩)
  have hl2 := layout hs hc2 (by intro a b _ _ h; simpa using h) hr (fun a ha => by
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hal a (.inr ha); exact ⟨h1, h2, h3, h4⟩)
  let β := beta env p.data.length g.stack (addrs g s.reg)
  have hβ : β = beta env p.data.length g.stack (addrs g s.reg) := rfl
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
  have hA0 : Agrees env g p.data.length β (read g p.data.length β s) s (atCall g p.data.length) := by
    intro P _ _
    rcases atCall_cases g p.data.length P with h | ⟨v, hm, -, h⟩
    · rw [h]; rfl
    · obtain ⟨l, v', h1, -, h2⟩ := pre1_is hs hm
      cases h1; exact h _ _ _ [] [] _ (h2 _ _)
  have hown0 : ∀ Q, (atCall g p.data.length Q).clean p.data.length = true → Q.own p.data.length = true := by
    intro Q hQ
    rcases atCall_cases g p.data.length Q with h | ⟨v, hm, -⟩
    · rw [h] at hQ; exact hQ
    · obtain ⟨l, v', h1, _⟩ := pre1_is hs hm
      cases h1; rfl
  have hA1 := agrees_after hc1 h8 hl1 hPost1 hA0 hown0 (fun e he => (hpre1 e he).1) hx1
  have hown1 : ∀ Q, (c1.after (atCall g p.data.length) Q).clean p.data.length = true → Q.own p.data.length = true := by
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
  have hwire : ∀ i, (Isa.wire g p.data.length c1 c2 i).Word x1 y1 (x2.getD i 0) := by
    intro i
    unfold Isa.wire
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
  have hfl : floor g s.reg + BitVec.ofNat 64 g.stack = s.reg spLoc := by rw [floor, BitVec.sub_add_cancel]
  refine ⟨n1 + n2, s2, _, run_append env n1 n2 u s s1 s2 _ _ hrun1 hrun2, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [known_is hA1 hown1 (fun e he => (hpre2 e he).1) hx2 (by rw [hret]; rfl) hPost2.rip, hret]
    rfl
  · have := hA2 (.reg spLoc) (hreg _) (by rw [hrsp]; rfl)
    rw [hrsp] at this
    simp only [read, evalK, hβ, beta_stack] at this
    rw [this, hfl]
  · intro l hl
    rcases hl with hl | hl
    rotate_left
    · have no : ∀ v, (Place.reg l, v) ∉ c1.post ++ c2.post := fun v hv => by
        have := List.all_eq_true.1 hcount _ hv
        exact absurd (of_decide_eq_true this) (Nat.not_lt.2 hl)
      rw [hPost2.regs l fun v hv => no v (List.mem_append_right _ hv),
        hPost1.regs l fun v hv => no v (List.mem_append_left _ hv)]
    have e := hsaved l (List.mem_append.1 hl)
    have cl : (atCall g p.data.length (.reg l)).clean p.data.length = true := by
      rcases atCall_cases g p.data.length (.reg l) with h | ⟨v, _, h, _⟩
      · rw [h]; rfl
      · exact h
    have := hA2 (.reg l) (hreg _) (by rw [e]; exact cl)
    rw [e] at this; exact this.trans (hA0 (.reg l) (hreg _) cl).symm
  · intro a
    rcases mem_post hc2 hl2 hPost2 a with e2 | e2
    · rw [e2]; exact mem_post hc1 hl1 hPost1 a
    · exact .inr e2
  · rw [bufs_eq (env := env) (p := p) (l := c1.pre) (x := x1) (y := []), bufs_eq (env := env) (p := p) (l := c2.post) (x := x2) (y := y2)]
    · apply hw y2 hR2
      apply word_data
      cases e : c2.post.lookup (.reg ret) with
      | none => trivial
      | some v => exact word_of_is (hPost2.places _ (lookup_mem e))
    · intro i a ha ho k j hj hk
      have hq := cells_all hout ha ho (show 8 * k < a.size by omega)
      cases e : c2.post.lookup (.cell (p.data.length + 1 + i) k) with
      | none => simp [e, Val.pure] at hq
      | some v =>
        rw [e] at hq
        obtain ⟨w, hv, hw⟩ := hPost2.places _ (lookup_mem e)
        have hok : placeOk g p.data.length (fun a => a.out || !g.alias) (.cell (p.data.length + 1 + i) k) = true := by
          have : ¬ (p.data.length + 1 + i = p.data.length) := by omega
          simp [placeOk, this, ha, ho]; omega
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

theorem AapcsPublic.validR {env p g status R top} (h : AapcsPublic env p g (Relates status R)) (hg : onWords g = true)
    (hf : ∀ x y, R ((List.range (g.places p.data.length false).length).map (x.getD · 0)) y → R x y) :
    ValidR env p (contract g p.data.length status top) (fun _ => True)
      (fun x y => R (x.take (g.places p.data.length false).length) y) := by
  simp only [onWords, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨hcl, hal⟩, h6⟩, h8⟩, h0⟩, hsz⟩ := hg
  generalize hnD : p.data.length = nD at hf ⊢
  intro β x s u L pre _
  have rStk0 : (⟨nD, 0, g.stack, true⟩ : Region) ∈ (contract g nD status top).regions := by simp [contract, regions2, stackRegions]
  have rTop0 : (⟨nD, g.stack + top, g.stack + top + 8, false⟩ : Region) ∈ (contract g nD status top).regions := by simp [contract]
  have rArg0 : ∀ i a, g.args[i]? = some a → (⟨nD + 1 + i, 0, a.size, a.out⟩ : Region) ∈ (contract g nD status top).regions :=
    fun i a ha => List.mem_append_left _ (List.mem_append_right _ (mem_argRegions.2 ⟨i, a, ha, by simp [hal], rfl⟩))
  have up : ∀ {r}, r ∈ (contract g nD status top).regions → r ∈ (contract g nD status top).all p := List.mem_append_right _
  have rStk := up rStk0
  have rTop := up rTop0
  have rArg := fun i a ha => up (rArg0 i a ha)
  have rDat : ∀ j d, p.data[j]? = some d → (⟨j, 0, d.size, false⟩ : Region) ∈ (contract g nD status top).all p :=
    fun j d hd => List.mem_append_left _ (by simpa using dataRegions_mem (k := 0) hd)
  have p1 : ∀ e ∈ pre1 g nD, Place.Is env β ((contract g nD status top).all p) x [] s e :=
    fun e he => pre.places e (List.mem_append_left _ he)
  have hsp : s.reg spLoc = addr β nD g.stack := p1 _ (List.mem_cons_self ..)
  have harg : ∀ i, i < g.args.length → s.reg (argReg i) = β (nD + 1 + i) := fun i hi => by
    have := p1 (.reg (argReg i), .ptr (nD + 1 + i) 0)
      (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
    simpa [Place.Is, Val.Is] using this
  have nw := L.nowrap _ rTop
  simp only at nw
  have vsp : (s.reg spLoc).toNat = (β nD).toNat + g.stack := by
    rw [hsp]; simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfl : floor g s.reg = β nD := by rw [floor, hsp, addr, BitVec.add_sub_cancel]
  have hlt : ∀ {i a}, g.args[i]? = some a → i < g.args.length := fun h => lt_of_getElem? h
  have hs : Pre env p g s := by
    refine ⟨pre.rip, ?_, fun v hv => ?_, by omega, fun j d hd => ?_, fun i a ha => ?_⟩
    · have := L.align _ (List.mem_cons_self ..)
      simp only at this
      rw [vsp]; omega
    · exact p1 (.reg fpcrLoc, .c v) (by simp [pre1, hv])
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
        simp only [Apart] at *; omega
      · have := L.sep _ (rArg i a ha) _ (rArg j b hb) ho (by simp; omega)
        rw [harg j (hlt hb)]; simp only [Apart] at *; omega
  obtain ⟨n, s', tr, hrun, post, spec, safe⟩ := h s u hs
  have hsz' : ∀ a ∈ g.args, a.size % 8 = 0 ∧ a.size < 2 ^ 64 := fun a ha => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    have a1 := L.sep _ rStk _ (rArg i a hi) rfl (by simp; omega)
    have a2 := L.nowrap _ (rArg i a hi)
    have := hsz a ha
    simp only at a1 a2; omega
  have cell : ∀ {b k r w}, r ∈ (contract g nD status top).all p → r.base = b → r.lo ≤ 8 * k → 8 * k + 8 ≤ r.hi →
      CellIs β ((contract g nD status top).all p) s.mem b k w → w = Isa.rd s.mem β b (8 * k) 8 := by
    intro b k r w hr e1 e2 e3 hc
    refine eq_of_bytes _ _ fun j hj => ?_
    rw [byteOf_rd _ _ _ _ _ _ hj (Nat.le_refl _), hc r hr j hj ⟨e1, by omega, by omega⟩]
  have inp : ∀ P i, (g.places nD false)[i]? = some P → x.getD i 0 = cellWord β s.mem P := by
    intro P i hP
    have := pre.places (P, .inp i) (List.mem_append_right _ (List.mem_map.2 ⟨(P, i),
      zipIdx_mem.2 (by rw [List.getElem?_append_left (lt_of_getElem? hP)]; exact hP), rfl⟩))
    obtain ⟨i', a, k, ha, _, hk, rfl⟩ := mem_places (List.mem_of_getElem? hP)
    obtain ⟨w, e, hc⟩ := this
    exact (show w = _ from e).symm.trans (cell (rArg i' a ha) rfl (by simp) (by simp only; omega) hc)
  have inpLink : x.getD (g.places nD false).length 0 = s.reg link := by
    have := pre.places (.reg link, .inp (g.places nD false).length) (List.mem_append_right _ (List.mem_map.2
      ⟨(.reg link, (g.places nD false).length), zipIdx_mem.2 (by simp), rfl⟩))
    exact (show s.reg link = _ from this).symm
  rw [Relates, bufs_words _ _ hsz' harg, bufs_words _ _ hsz' harg] at spec
  have hx : (g.places nD false).map (cellWord β s.mem) =
      (List.range (g.places nD false).length).map ((x.take (g.places nD false).length).getD · 0) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < (g.places nD false).length := by simpa using h1
    have := inp (g.places nD false)[i] i (by simp)
    simp only [List.getElem_map, List.getElem_range, ← this, List.getD_eq_getElem?_getD, List.getElem?_take, hi, ite_true]
  rw [hx] at spec
  replace rel := hf _ _ spec
  generalize spec : ((g.places nD true).map (cellWord β s'.mem) ++ if status = true then [s'.reg ret] else []) = y at rel
  have within : ∀ {a b n}, Within a (β b) n → ∃ o, o < n ∧ a = addr β b o := by
    intro a b n ⟨h1, h2⟩
    refine ⟨a.toNat - (β b).toNat, by omega, BitVec.eq_of_toNat_eq ?_⟩
    have := a.isLt
    rw [addr_val (by omega)]; omega
  refine ⟨n, s', tr, y, hrun, ⟨?_, fun e he => ?_, fun l hl => post.saved l ?_, fun a => ?_⟩, rel, fun e he => ?_⟩
  · show s'.rip = x.getD _ 0
    rw [post.rip, inpLink]
  · simp only [contract, List.mem_append, List.mem_cons, List.mem_map] at he
    rcases he with (⟨⟨P, j⟩, hm, rfl⟩ | rfl | ⟨l, _, rfl⟩) | ⟨k, _, rfl⟩
    · have hm := zipIdx_mem.1 hm
      by_cases hj : j < (g.places nD true).length
      · rw [List.getElem?_append_left hj] at hm
        obtain ⟨i, a, k, ha, _, hk, rfl⟩ := mem_places (List.mem_of_getElem? hm)
        refine ⟨Isa.rd s'.mem β (nD + 1 + i) (8 * k) 8, getD_words spec ?_,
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
    · show s'.reg spLoc = _
      rw [post.sp, hsp]; rfl
    · trivial
    · obtain ⟨w, hw⟩ := cellIs_exists β ((contract g nD status top).all p) s'.mem nD k
      exact ⟨w, trivial, hw⟩
  · refine Classical.byContradiction fun hn => ?_
    have hn1 : l ∉ calleeSaved ++ g.kept := fun c => hn (.inl c)
    have hn2 : l < Loc.count := Nat.lt_of_not_le fun c => hn (.inr c)
    by_cases c1 : l = spLoc
    · subst c1; exact hl _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    by_cases c2 : status = true ∧ l = ret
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
  · have inside : ∀ (r : Region), r ∈ (contract g nD status top).all p → (β r.base).toNat + r.lo ≤ e.addr.toNat →
        e.addr.toNat + e.size ≤ (β r.base).toNat + r.hi → (e.isStore = true → r.w = true) →
        Event.Safe β ((contract g nD status top).all p) e := by
      intro r hr h1 h2 h3
      refine .inr ⟨r, hr, e.addr.toNat - (β r.base).toNat, by omega, by omega, BitVec.eq_of_toNat_eq ?_, h3⟩
      have := e.addr.isLt
      rw [addr_val (by omega)]; omega
    rcases safe e he with h1 | h1 | ⟨i, a, ha, h1, h2⟩ | ⟨h2, j, d, hd, h1⟩
    · exact .inl h1
    · rw [hfl] at h1; exact inside _ rStk h1.1 h1.2 fun _ => rfl
    · rw [harg i (hlt ha)] at h1; exact inside _ (rArg i a ha) h1.1 h1.2 h2
    · rw [← (L.data j d hd).1] at h1; exact inside _ (rDat j d hd) h1.1 h1.2 (by simp [h2])

variable {env : Env} {p : Program} {G : (List W → List W) → Calls} {J : Nat} {ids : List Nat} {f0 : List W → List W}

/-- An AArch64 function whose second part calls one routine that is some member of a family meets a specification
that holds for all members, in the sense of `AapcsPublic`: nothing on time or on clearing. -/
theorem public_sound {e : Entry} {f1 f2 : Fn} {w : Wiring} {tail : Nat} {spec} {Q : (List W → List W) → Prop}
    (hl : Loaded env p) (h : checkR p e f1 f2 w tail ids = true) (fam : Family G J ids) (q0 : Q f0) (out : tail ∉ ids)
    (h1 : ∀ u ∈ e.first.uses, u.Valid env p (G f0))
    (h2 : ∀ u ∈ e.second.uses, if u.f ∈ [tail] then
      u.ValidR env p (G f0) (fun _ x y => ∃ f, Q f ∧ y = (G f).fn tail x) else u.Valid env p (G f0))
    (hw : ∀ f, Q f → WordSpec w (f1.eval (G f)) (f2.eval (G f)) (f1.Pre (G f)) (f2.Pre (G f)) spec)
    (n2 : f2.body.all (!isAssert ·) = true) : AapcsPublic env p e.sig spec := by
  intro s u pre
  have total := fam.total f0
  have same := fam.same
  simp only [checkR, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨h5, h6⟩, h7⟩, k1⟩, ⟨pa, ar, k, ra⟩, ec, k2, k3⟩ := h
  have al := pre.align
  have lt := Nat.mod_lt (s.reg spLoc).toNat h6
  have m8 : (s.reg spLoc).toNat % e.m % 16 = 0 := by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h5)]; exact al
  have := h7 ((s.reg spLoc).toNat % e.m / 16) (by omega)
  rw [show 16 * ((s.reg spLoc).toNat % e.m / 16) = (s.reg spLoc).toNat % e.m by omega] at this
  unfold checkAtR at this
  split at this
  case h_2 => cases this
  rename_i c1 g1 c2 g2 e1 e2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, rfl⟩ := this
  have adm : Admits (G f0) [tail] (fun _ x y => ∃ f, Q f ∧ y = (G f).fn tail x) (G f0) :=
    ⟨rfl, fun _ _ => rfl, fun f m x => by cases List.mem_singleton.1 m; exact ⟨f0, q0, rfl⟩⟩
  have v1 := (check_sound hl e1 h1).toR.noPub
  have v2 := (checkR_sound hl e2 adm h2).noPub
  suffices w : WordSpecR (wiring e.sig p.data.length { c1 with pub := [] } { c2 with pub := [] } g2.nIn) _ _ _ _ spec by
    exact public_of_check v1 v2 ha w s u pre rfl
  refine fun x1 => ⟨(hw f0 q0 x1).1, ?_⟩
  rintro _ rfl x2 wired
  refine ⟨fun F' A' t m => ?_, ?_⟩
  · have := List.all_eq_true.1 n2 t m
    cases t with
    | app g a k => show F'.pre _ _; rw [A'.pre]; exact total _ _
    | assert a => cases this
    | _ => trivial
  · rintro _ ⟨F', A', rfl⟩ st hst
    have off : ∀ f, ∀ i ∈ ids, F'.fn i = (G f).fn i := fun f i m =>
      (A'.same i fun k => out (List.mem_singleton.1 k ▸ m)).trans (same _ _ i m)
    obtain ⟨f, qf, ef⟩ := A'.rel tail (List.mem_singleton.2 rfl)
      (ar.map (·.eval fun i => (pa.foldl (Stmt.exec F'.fn) ((List.range g2.nIn).map (x2.getD · 0)).toArray).getD i 0))
    have ev : g2.eval F' x2 = g2.eval (G f) x2 := by
      simp only [Fn.eval, Fn.nodes, atCall_eq ec, List.foldl_append, List.foldl_cons]
      rw [foldl_congr_in (off f) ra _ k3, ← foldl_congr_in (off f) pa _ k2]
      simp only [Stmt.exec, ef]
    rw [ev] at hst ⊢
    refine ((hw f qf x1).2 x2 fun i => ?_).2 st hst
    rw [← eval_congr_in (same f0 f) k1]; exact wired i

theorem rel_sound {top : Nat} {e : Entry} {f2 : Fn} {rel : List Nat} {F : Calls} {R} {S : List W → List W → Prop}
    (hl : Loaded env p) (h : A64.rel p e f2 rel = true) (A : Admits F rel R F)
    (hp : ∀ F', Admits F rel R F' → ∀ x g a k, Stmt.app g a k ∈ f2.body → F.pre g (a.map (·.eval (f2.nodes F'.fn x))))
    (hu : ∀ u ∈ e.second.uses, if u.f ∈ rel then u.ValidR env p F R else u.Valid env p F)
    (hs : ∀ F', Admits F rel R F' → ∀ x, S x (f2.eval F' x))
    (hx : ∀ x y, S ((List.range f2.nIn).map (x.getD · 0)) y → S x y) :
    ValidR env p (contract e.sig p.data.length true top) (fun _ => True) fun x y => S (x.take f2.nIn) y := by
  simp only [A64.rel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true (l := List.range _), List.mem_range,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h5, h6⟩, h7⟩, u1⟩, na⟩, ow⟩, len⟩ := h
  rw [← len] at hx ⊢
  refine AapcsPublic.validR (fun s u pre => ?_) ow hx
  have al := pre.align
  have lt := Nat.mod_lt (s.reg spLoc).toNat h6
  have m8 : (s.reg spLoc).toNat % e.m % 16 = 0 := by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h5)]; exact al
  have := h7 ((s.reg spLoc).toNat % e.m / 16) (by omega)
  rw [show 16 * ((s.reg spLoc).toNat % e.m / 16) = (s.reg spLoc).toNat % e.m by omega] at this
  unfold relAt at this
  split at this
  case h_2 => cases this
  rename_i c1 g1 c2 g2 e1 e2
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this
  obtain ⟨⟨⟨b1, rfl⟩, ha⟩, pl⟩ := this
  have v1 := (check_sound (F := F) hl e1 (by show ∀ u ∈ e.first.uses, _; rw [u1]; nofun)).toR
  refine public_of_check (n := g2.nIn) v1 (checkR_sound hl e2 A hu) ha
    (fun x1 => ⟨fun t m => (by rw [b1] at m; cases m), ?_⟩) s u pre rfl
  rintro _ rfl x2 wired
  refine ⟨fun F' A' t m => ?_, ?_⟩
  · have := List.all_eq_true.1 na t m
    cases t with
    | app g a k => show F'.pre _ _; rw [A'.pre]; exact hp F' A' _ g a k m
    | assert a => cases this
    | _ => trivial
  · rintro _ ⟨F', A', rfl⟩ st hst
    have := ((wordSpec_computes (F := F') (g1 := g1.eval F) (P1 := fun _ => True) (P2 := fun _ => True) pl (fun _ => trivial)
      (fun _ => trivial) x1).2 x2 wired).2 st hst
    unfold Relates
    rw [show _ = _ from this]
    exact hs F' A' _

end Isa.A64
